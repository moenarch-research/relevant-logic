/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import RelevantLogic

/-! Positive and negative instances of the central definitions, and non-vacuity of the theorems. -/

namespace RelevantLogicTest

open RelevantLogic Scheme

/-! ### Frames -/

/-- The frame with one point. On it the connectives are classical. -/
def onePoint : Frame Unit where
  base := ()
  R _ _ _ := True
  star := id
  base_refl _ := trivial
  star_star _ := rfl
  star_anti := id
  anti_left _ := id
  anti_mid _ := id
  mono_right _ := id

example (V : onePoint.Valuation ℕ) (φ ψ : Formula ℕ) :
    (onePoint.Holds V () (φ ⇒ ψ) ↔ (onePoint.Holds V () φ → onePoint.Holds V () ψ)) ∧
      (onePoint.Holds V () (∼φ) ↔ ¬ onePoint.Holds V () φ) :=
  ⟨⟨fun h => h () () trivial, fun h _ _ _ => h⟩, Iff.rfl⟩

/-- All conditions hold on the one-point frame, so the hypotheses of soundness can be satisfied for
every set of schemes. -/
example : ∀ s : Scheme, s.Condition onePoint := by
  intro s; cases s <;> simp [Scheme.Condition, onePoint]

/-- Hence no extension of B is inconsistent: an atom is never provable. -/
example (S : Set Scheme) : ¬ Provable S (.atom 0 : Formula ℕ) := fun h =>
  h.valid (F := onePoint) (fun s _ => by cases s <;> simp [Scheme.Condition, onePoint])
    ⟨fun _ _ => False, fun _ => id⟩

/-- The order of a frame need not be equality. In `paradoxFrame` it goes from `true` to `false`. -/
example : paradoxFrame.R false true false ∧ ¬ paradoxFrame.R false false true := by decide

/-- A set that is not closed upwards is no valuation: truth would not be preserved. -/
example : ¬ ∃ V : paradoxFrame.Valuation Unit, V.holds true () ∧ ¬ V.holds false () :=
  fun ⟨V, h₁, h₂⟩ => h₂ (V.mono (show paradoxFrame.R false true false by decide) h₁)

/-! ### Routley and Meyer's postulates -/

/-- `paradoxFrame` satisfies the six postulates, and `Frame.ofRoutleyMeyer` returns it. -/
example : Frame.ofRoutleyMeyer false (fun a b c => (a || b || !c) = true) not
    (by decide) (by decide) (by decide) (by decide) (by decide) = paradoxFrame := rfl

/-- The postulates are equivalent to a longer list that is common in the literature, for example in
K. Bimbó, J. M. Dunn and N. Ferenz, *Two manuscripts, one by Routley, one by Meyer* (2018),
Definition 3.1, with the two conditions on the star added. -/
example {W : Type} (o : W) (R : W → W → W → Prop) (s : W → W) :
    ((∀ a, R o a a) ∧ (∀ a, R a a a) ∧
      (∀ a b c d, (∃ x, R a b x ∧ R x c d) → ∃ x, R a c x ∧ R x b d) ∧
      (∀ a b c, (∃ x, R o a x ∧ R x b c) → R a b c) ∧
      (∀ a b c, R a b c → R a (s c) (s b)) ∧ ∀ a, s (s a) = a) ↔
    ((∀ a, R o a a) ∧ (∀ a, R a a a) ∧ (∀ a b c, R a b c ↔ R b a c) ∧
      (∀ a b c d e, R a b c → R c d e → ∃ x, R a d x ∧ R x b e) ∧
      (∀ a b c d e, R a b c → R c d e → ∃ x, R a x e ∧ R b d x) ∧
      (∀ a b c d, R a b c → R o d a → R d b c) ∧ (∀ a b c d, R a b c → R o c d → R a b d) ∧
      (∀ a b c, R a b c → R a (s c) (s b)) ∧ ∀ a, s (s a) = a) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    have comm {a b c : W} : R a b c → R b a c := Frame.comm_of_postulates o R h₁ h₃ h₄
    refine ⟨h₁, h₂, fun a b c => ⟨comm, comm⟩, fun a b c d e h h' => h₃ a b d e ⟨c, h, h'⟩,
      fun a b c d e h h' => ?_, fun a b c d h h' => h₄ _ _ _ ⟨_, h', h⟩,
      fun a b c d h h' => (Frame.ofRoutleyMeyer o R s h₁ h₃ h₄ h₅ h₆).mono_right h' h, h₅, h₆⟩
    obtain ⟨x, hx, hy⟩ := h₃ b a d e ⟨c, comm h, h'⟩
    exact ⟨x, comm hy, hx⟩
  · rintro ⟨h₁, h₂, -, h₄, -, h₆, -, h₈, h₉⟩
    exact ⟨h₁, h₂, fun a b c d ⟨x, h, h'⟩ => h₄ a b x c d h h',
      fun a b c ⟨x, h, h'⟩ => h₆ _ _ _ _ h' h, h₈, h₉⟩

/-- A frame for B need not satisfy the postulate `R a a a`. -/
example : ¬ basicFrame.R true true true := by decide

/-- A frame for R in general: whatever satisfies the postulates validates the theorems of R. -/
example {W : Type} (base : W) (R : W → W → W → Prop) (star : W → W) (p₁ : ∀ a, R base a a)
    (p₂ : ∀ a, R a a a) (p₃ : ∀ a b c d, (∃ x, R a b x ∧ R x c d) → ∃ x, R a c x ∧ R x b d)
    (p₄ : ∀ a b c, (∃ x, R base a x ∧ R x b c) → R a b c)
    (p₅ : ∀ a b c, R a b c → R a (star c) (star b)) (p₆ : ∀ a, star (star a) = a)
    {φ : Formula ℕ} (h : ProvableR φ) :
    (Frame.ofRoutleyMeyer base R star p₁ p₃ p₄ p₅ p₆).Valid φ :=
  h.valid fun _ hs => Frame.condition_ofRoutleyMeyer base R star p₁ p₂ p₃ p₄ p₅ p₆
    (by rintro rfl; simp [Scheme.R] at hs) (by rintro rfl; simp [Scheme.R] at hs)

/-! ### Correspondence -/

/-- Correspondence at work: contraction fails on `contractionFrame` and holds on `paradoxFrame`. -/
example : ¬ contractionFrame.Valid
      ((.atom 0 ⇒ .atom 0 ⇒ .atom 1) ⇒ (.atom 0 ⇒ .atom 1) : Formula (Fin 3)) ∧
    paradoxFrame.Valid
      ((.atom 0 ⇒ .atom 0 ⇒ .atom 1) ⇒ (.atom 0 ⇒ .atom 1) : Formula (Fin 3)) :=
  ⟨(Scheme.valid_iff_condition (s := .contraction)).not.mpr (by decide),
    (Scheme.valid_iff_condition (s := .contraction)).mpr (by decide)⟩

/-- Three different atoms are needed. With one atom for all letters, weakening is mingle, which
`paradoxFrame` validates although it does not satisfy the condition of weakening. -/
example : paradoxFrame.Valid (weakening.inst (.atom 0) (.atom 0) (.atom 0) : Formula (Fin 1)) ∧
    ¬ weakening.Condition paradoxFrame :=
  ⟨Scheme.Condition.valid (s := .mingle) (by decide) (.atom 0) (.atom 0) (.atom 0), by decide⟩

/-! ### Systems -/

/-- The systems are ordered as their names suggest. -/
example : Scheme.B ⊆ Scheme.DW ∧ Scheme.DW ⊆ Scheme.TW ∧ Scheme.TW ⊆ Scheme.T ∧
    Scheme.RW ⊆ Scheme.R ∧ Scheme.R ⊆ Scheme.RM := by
  simp [Scheme.B, Scheme.DW, Scheme.TW, Scheme.T, Scheme.RW, Scheme.R, Scheme.RM,
    Set.insert_subset_iff]

/-- A frame whose star is the identity. The point `true` sees only `true, false, false`. -/
def ticketFrame : Frame Bool where
  base := false
  R a b c := if a then b = false ∧ c = false else b = c
  star := id
  base_refl := by decide
  star_star := by decide
  star_anti := by decide
  anti_left := by decide
  anti_mid := by decide
  mono_right := by decide

instance (a b c : Bool) : Decidable (ticketFrame.R a b c) :=
  inferInstanceAs (Decidable (if a then _ ∧ _ else _))

/-- Each system from B to T has an axiom that the one before does not prove: contraposition is new
in DW, prefixing and suffixing are new in TW, contraction and reductio are new in T. -/
example : let new (S S' : Set Scheme) (s : Scheme) :=
      Provable S' (s.inst (.atom 0) (.atom 1) (.atom 2) : Formula (Fin 3)) ∧
        ¬ Provable S (s.inst (.atom 0) (.atom 1) (.atom 2) : Formula (Fin 3))
    new Scheme.B Scheme.DW contraposition ∧ new Scheme.DW Scheme.TW prefixing ∧
      new Scheme.DW Scheme.TW suffixing ∧ new Scheme.TW Scheme.T contraction ∧
      new Scheme.TW Scheme.T reductio := by
  have hDW : ∀ s ∈ Scheme.DW, s.Condition ticketFrame := by
    simp only [Scheme.DW, Set.mem_singleton_iff, forall_eq]
    decide
  have hTW : ∀ s ∈ Scheme.TW, s.Condition contractionFrame := by
    simp only [Scheme.TW, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    decide
  exact ⟨⟨.scheme (by simp [Scheme.DW]) _ _ _, Provable.not_scheme_B _⟩,
    ⟨.scheme (by simp [Scheme.TW]) _ _ _, Provable.not_inst _ hDW (by decide)⟩,
    ⟨.scheme (by simp [Scheme.TW]) _ _ _, Provable.not_inst _ hDW (by decide)⟩,
    ⟨.scheme (by simp [Scheme.T]) _ _ _, Provable.not_inst _ hTW (by decide)⟩,
    ⟨.scheme (by simp [Scheme.T]) _ _ _, Provable.not_inst _ hTW (by decide)⟩⟩

/-- T is properly contained in R: assertion is not a theorem of T. -/
example : ¬ Provable Scheme.T (.atom 0 ⇒ (.atom 0 ⇒ .atom 1) ⇒ .atom 1 : Formula (Fin 3)) :=
  Provable.not_inst (s := .assertion) assertionFrame
    (by simp only [Scheme.T, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
          forall_eq]
        decide) (by decide)

/-- Variable sharing needs its hypothesis: with weakening, `p ⇒ (q ⇒ q)` is provable. -/
example : Provable {.weakening} (.atom 0 ⇒ .atom 1 ⇒ .atom 1 : Formula (Fin 2)) :=
  (Provable.scheme (s := .weakening) rfl (.atom 1 ⇒ .atom 1) (.atom 0) (.atom 0)).mp (.identity _)

/-- The matrix refutes some formulas and validates others, so soundness for it says something. -/
example : (Belnap.p1.imp .p1).designated = true ∧ (Belnap.p1.imp .p2).designated = false := by
  decide

end RelevantLogicTest
