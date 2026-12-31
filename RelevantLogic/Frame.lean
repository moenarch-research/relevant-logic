/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import RelevantLogic.Hilbert
public import Mathlib.Data.Fintype.Defs

/-!
# Routley–Meyer frames

A frame has a ternary relation `R`, a base point and an involution, the Routley star. The relation
interprets implication, the star interprets negation, and the base point is where theorems hold. See
R. Routley and R. K. Meyer, *The semantics of entailment* (1973).

`Frame` has the conditions that make every theorem of B hold at the base point. Each axiom scheme
has a condition of its own, given by `Scheme.Condition`. `Frame.ofRoutleyMeyer` builds a frame from
the six postulates of Routley and Meyer for the logic R.

Presentations of the semantics for B differ in detail. Many use a set of normal points in place of
a single base point. Some ask only that `R` is closed downwards in its first place, and the proof of
soundness uses no more than this. Here `R` is monotone in all three places, as in S. Read, *Relevant
Logic* (1988), ch. 5. The correspondence theorem uses the conditions on the second and third place.

## Main results

* `Frame.Holds.mono`: truth is preserved along the order of the frame.
* `Provable.valid`: soundness. If a frame satisfies the condition of each scheme in `S`, then the
  theorems of B with `S` hold at its base point.
* `Scheme.valid_iff_condition`: correspondence. A frame validates a scheme iff it satisfies its
  condition.
* `Frame.condition_ofRoutleyMeyer`: the frames of Routley and Meyer satisfy the conditions of all
  schemes other than mingle and weakening. So R is sound for them, by `ProvableR.valid`.

Completeness is not proved here.
-/

@[expose] public section

namespace RelevantLogic

universe u v

/-- A Routley–Meyer frame for the basic logic B, with one base point. -/
structure Frame (W : Type u) where
  /-- The base point, at which theorems hold. -/
  base : W
  /-- The ternary relation. -/
  R : W → W → W → Prop
  /-- The Routley star. -/
  star : W → W
  /-- Every point is below itself in the order `R base`. -/
  base_refl : ∀ a, R base a a
  /-- The star is an involution. -/
  star_star : ∀ a, star (star a) = a
  /-- The star reverses the order. -/
  star_anti : ∀ {a b}, R base a b → R base (star b) (star a)
  /-- `R` is closed downwards in its first place. -/
  anti_left : ∀ {a b c d}, R base a b → R b c d → R a c d
  /-- `R` is closed downwards in its second place. -/
  anti_mid : ∀ {a b c d}, R base a b → R c b d → R c a d
  /-- `R` is closed upwards in its third place. -/
  mono_right : ∀ {a b c d}, R base a b → R c d a → R c d b

variable {W : Type u} {Atom : Type v}

/-- A valuation assigns to each atom a set of points that is closed upwards. -/
structure Frame.Valuation (F : Frame W) (Atom : Type v) where
  /-- The points at which an atom holds. -/
  holds : W → Atom → Prop
  /-- Atoms are preserved along the order. -/
  mono : ∀ {a b : W} {p : Atom}, F.R F.base a b → holds a p → holds b p

namespace Frame

variable (F : Frame W)

/-- Truth of a formula at a point. An implication holds at `a` if for all `b` and `c` with `R a b c`
the consequent holds at `c` whenever the antecedent holds at `b`. A negation holds at `a` if the
negated formula does not hold at the star of `a`. -/
def Holds (V : F.Valuation Atom) : W → Formula Atom → Prop
  | a, .atom p => V.holds a p
  | a, ∼φ => ¬ Holds V (F.star a) φ
  | a, φ ⋏ ψ => Holds V a φ ∧ Holds V a ψ
  | a, φ ⋎ ψ => Holds V a φ ∨ Holds V a ψ
  | a, φ ⇒ ψ => ∀ b c, F.R a b c → Holds V b φ → Holds V c ψ

/-- A formula is valid on a frame if it holds at the base point under every valuation. -/
def Valid (φ : Formula Atom) : Prop := ∀ V : F.Valuation Atom, F.Holds V F.base φ

variable {F} {V : F.Valuation Atom} {φ ψ : Formula Atom}

/-- Truth is preserved along the order `R base`. -/
theorem Holds.mono {a b : W} (hab : F.R F.base a b) (h : F.Holds V a φ) : F.Holds V b φ := by
  induction φ generalizing a b with
  | atom p => exact V.mono hab h
  | neg φ ih => exact fun h' => h (ih (F.star_anti hab) h')
  | conj φ ψ ih₁ ih₂ => exact ⟨ih₁ hab h.1, ih₂ hab h.2⟩
  | disj φ ψ ih₁ ih₂ => exact h.imp (ih₁ hab) (ih₂ hab)
  | imp φ ψ => exact fun c d hR => h c d (F.anti_left hab hR)

/-- An implication holds at the base point iff truth is preserved from antecedent to consequent at
every point. -/
theorem holds_base_imp_iff :
    F.Holds V F.base (φ ⇒ ψ) ↔ ∀ a, F.Holds V a φ → F.Holds V a ψ :=
  ⟨fun h a => h a a (F.base_refl a), fun h a _ hab hφ => (h a hφ).mono hab⟩

/-- A double negation is true at the same points as the formula. -/
theorem holds_neg_neg_iff {a : W} : F.Holds V a (∼∼φ) ↔ F.Holds V a φ := by
  simp only [Holds, F.star_star, not_not]

end Frame

/-! ### Conditions for the schemes -/

/-- The condition on frames that belongs to a scheme. -/
def Scheme.Condition (F : Frame W) : Scheme → Prop
  | prefixing => ∀ a b c d, (∃ x, F.R a b x ∧ F.R x c d) → ∃ y, F.R b c y ∧ F.R a y d
  | suffixing => ∀ a b c d, (∃ x, F.R a b x ∧ F.R x c d) → ∃ y, F.R a c y ∧ F.R b y d
  | contraction => ∀ a b c, F.R a b c → ∃ x, F.R a b x ∧ F.R x b c
  | assertion => ∀ a b c, F.R a b c → F.R b a c
  | permutation => ∀ a b c d, (∃ x, F.R a b x ∧ F.R x c d) → ∃ x, F.R a c x ∧ F.R x b d
  | contraposition => ∀ a b c, F.R a b c → F.R a (F.star c) (F.star b)
  | reductio => ∀ a, F.R a (F.star a) a
  | excludedMiddle => F.R F.base (F.star F.base) F.base
  | conjunctiveAssertion => ∀ a, F.R a a a
  | mingle => ∀ a b c, F.R a b c → F.R F.base a c ∨ F.R F.base b c
  | weakening => ∀ a b c, F.R a b c → F.R F.base a c

open Frame

/-- A frame that satisfies the condition of a scheme validates all its instances. -/
theorem Scheme.Condition.valid {F : Frame W} {s : Scheme} (h : s.Condition F)
    (φ ψ χ : Formula Atom) : F.Valid (s.inst φ ψ χ) := by
  intro V
  cases s with
  | prefixing =>
    refine holds_base_imp_iff.mpr fun a ha b x hx hb c d hd hc => ?_
    obtain ⟨y, hy, hd⟩ := h a b c d ⟨x, hx, hd⟩
    exact ha y d hd (hb c y hy hc)
  | suffixing =>
    refine holds_base_imp_iff.mpr fun a ha b x hx hb c d hd hc => ?_
    obtain ⟨y, hy, hd⟩ := h a b c d ⟨x, hx, hd⟩
    exact hb y d hd (ha c y hy hc)
  | contraction =>
    refine holds_base_imp_iff.mpr fun a ha b c hc hb => ?_
    obtain ⟨x, hx, hc⟩ := h a b c hc
    exact ha b x hx hb b c hc hb
  | assertion => exact holds_base_imp_iff.mpr fun a ha b c hc hb => hb a c (h a b c hc) ha
  | permutation =>
    refine holds_base_imp_iff.mpr fun a ha b x hx hb c d hd hc => ?_
    obtain ⟨y, hy, hd⟩ := h a b c d ⟨x, hx, hd⟩
    exact ha c y hy hc b d hd hb
  | contraposition =>
    refine holds_base_imp_iff.mpr fun a ha b c hc hb hφ => ?_
    have := ha _ _ (h a b c hc) hφ
    simp only [Holds, F.star_star] at this
    exact this hb
  | reductio => exact holds_base_imp_iff.mpr fun a ha hφ => ha _ _ (h a) hφ hφ
  | excludedMiddle => exact or_iff_not_imp_left.mpr fun hn hφ => hn (hφ.mono h)
  | conjunctiveAssertion => exact holds_base_imp_iff.mpr fun a ha => ha.2 a a (h a) ha.1
  | mingle =>
    exact holds_base_imp_iff.mpr fun a ha b c hc hb => (h a b c hc).elim ha.mono hb.mono
  | weakening => exact holds_base_imp_iff.mpr fun a ha b c hc _ => ha.mono (h a b c hc)

/-- Soundness. If a frame satisfies the condition of each scheme in `S`, then every theorem of the
extension of B by `S` is valid on it. -/
theorem Provable.valid {S : Set Scheme} {φ : Formula Atom} (h : Provable S φ) {F : Frame W}
    (hF : ∀ s ∈ S, s.Condition F) : F.Valid φ := by
  intro V
  induction h with
  | identity => exact holds_base_imp_iff.mpr fun _ => id
  | conjLeft => exact holds_base_imp_iff.mpr fun _ => And.left
  | conjRight => exact holds_base_imp_iff.mpr fun _ => And.right
  | conjIntro =>
    exact holds_base_imp_iff.mpr fun _ h b c hc hb => ⟨h.1 b c hc hb, h.2 b c hc hb⟩
  | disjLeft => exact holds_base_imp_iff.mpr fun _ => .inl
  | disjRight => exact holds_base_imp_iff.mpr fun _ => .inr
  | disjElim =>
    exact holds_base_imp_iff.mpr fun _ h b c hc hb => hb.elim (h.1 b c hc) (h.2 b c hc)
  | distrib =>
    exact holds_base_imp_iff.mpr fun _ h => h.2.imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)
  | negNeg => exact holds_base_imp_iff.mpr fun _ => holds_neg_neg_iff.mp
  | scheme hs φ ψ χ => exact (hF _ hs).valid φ ψ χ V
  | mp _ _ ih₁ ih₂ => exact holds_base_imp_iff.mp ih₁ _ ih₂
  | adj _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | «prefix» χ _ ih =>
    exact holds_base_imp_iff.mpr fun _ h b c hc hb => holds_base_imp_iff.mp ih c (h b c hc hb)
  | suffix χ _ ih =>
    exact holds_base_imp_iff.mpr fun _ h b c hc hb => h b c hc (holds_base_imp_iff.mp ih b hb)
  | contrapose _ ih =>
    refine holds_base_imp_iff.mpr fun a ha hφ => ?_
    have := holds_base_imp_iff.mp ih _ hφ
    simp only [Holds, F.star_star] at this
    exact this ha

/-- Theorems of B are valid on every frame. -/
theorem Provable.valid_of_B {φ : Formula Atom} (h : Provable Scheme.B φ) (F : Frame W) :
    F.Valid φ := h.valid (by simp [Scheme.B])

/-! ### Correspondence -/

/-- A valuation of three atoms, given by three sets that are closed upwards. -/
private def valuation₃ (F : Frame W) (P Q X : W → Prop)
    (hP : ∀ {a b}, F.R F.base a b → P a → P b) (hQ : ∀ {a b}, F.R F.base a b → Q a → Q b)
    (hX : ∀ {a b}, F.R F.base a b → X a → X b) : F.Valuation (Fin 3) where
  holds a
    | 0 => P a
    | 1 => Q a
    | 2 => X a
  mono {_ _ p} h := match p with
    | 0 => hP h
    | 1 => hQ h
    | 2 => hX h

/-- Correspondence. A frame validates the instance of a scheme for three different atoms iff it
satisfies the condition of the scheme, and then it validates all instances. -/
theorem Scheme.valid_iff_condition {F : Frame W} {s : Scheme} :
    F.Valid (s.inst (.atom 0) (.atom 1) (.atom 2) : Formula (Fin 3)) ↔ s.Condition F := by
  refine ⟨fun h => ?_, fun h => h.valid _ _ _⟩
  -- In each case the atoms hold at the least sets that make the antecedents true.
  have up (c : W) {a b : W} (hab : F.R F.base a b) (h : F.R F.base c a) : F.R F.base c b :=
    F.mono_right hab h
  cases s with
  | prefixing =>
    rintro a b c d ⟨x, hx, hd⟩
    exact holds_base_imp_iff.mp (h (valuation₃ F (fun y => F.R b c y)
      (fun z => ∃ y, F.R b c y ∧ F.R a y z) (fun y => F.R F.base c y) F.mono_right
      (fun hab ⟨y, h₁, h₂⟩ => ⟨y, h₁, F.mono_right hab h₂⟩) (up c))) a
      (fun y _ hz hy => ⟨y, hy, hz⟩) b x hx (fun _ _ hy hc => F.anti_mid hc hy) c d hd
      (F.base_refl c)
  | suffixing =>
    rintro a b c d ⟨x, hx, hd⟩
    exact holds_base_imp_iff.mp (h (valuation₃ F (fun y => F.R F.base c y) (fun y => F.R a c y)
      (fun z => ∃ y, F.R a c y ∧ F.R b y z) (up c) F.mono_right
      (fun hab ⟨y, h₁, h₂⟩ => ⟨y, h₁, F.mono_right hab h₂⟩))) a
      (fun _ _ hy hc => F.anti_mid hc hy) b x hx (fun y _ hz hy => ⟨y, hy, hz⟩) c d hd
      (F.base_refl c)
  | contraction =>
    intro a b c hc
    exact holds_base_imp_iff.mp (h (valuation₃ F (fun y => F.R F.base b y)
      (fun z => ∃ x, F.R a b x ∧ F.R x b z) (fun _ => False) (up b)
      (fun hab ⟨y, h₁, h₂⟩ => ⟨y, h₁, F.mono_right hab h₂⟩) (fun _ => id))) a
      (fun _ x hx hb _ _ hz hb' => ⟨x, F.anti_mid hb hx, F.anti_mid hb' hz⟩) b c hc
      (F.base_refl b)
  | assertion =>
    intro a b c hc
    exact holds_base_imp_iff.mp (h (valuation₃ F (fun y => F.R F.base a y) (fun y => F.R b a y)
      (fun _ => False) (up a) F.mono_right (fun _ => id))) a (F.base_refl a) b c hc
      fun _ _ hy ha => F.anti_mid ha hy
  | permutation =>
    rintro a b c d ⟨x, hx, hd⟩
    exact holds_base_imp_iff.mp (h (valuation₃ F (fun y => F.R F.base c y)
      (fun y => F.R F.base b y) (fun z => ∃ x, F.R a c x ∧ F.R x b z) (up c) (up b)
      (fun hab ⟨y, h₁, h₂⟩ => ⟨y, h₁, F.mono_right hab h₂⟩))) a
      (fun _ y hy hc' _ _ hz hb' => ⟨y, F.anti_mid hc' hy, F.anti_mid hb' hz⟩) b x hx
      (F.base_refl b) c d hd (F.base_refl c)
  | contraposition =>
    intro a b c hc
    by_contra hno
    refine holds_base_imp_iff.mp (h (valuation₃ F (fun y => F.R F.base (F.star c) y)
      (fun y => ¬ F.R a (F.star c) (F.star y)) (fun _ => False) (up _)
      (fun hab h₁ h₂ => h₁ (F.mono_right (F.star_anti hab) h₂)) (fun _ => id))) a
      (fun _ z hz hp hq => ?_) b c hc hno (F.base_refl _)
    have hq : ¬ F.R a (F.star c) (F.star (F.star z)) := hq
    rw [F.star_star] at hq
    exact hq (F.anti_mid hp hz)
  | reductio =>
    intro a
    by_contra hno
    refine holds_base_imp_iff.mp (h (valuation₃ F (fun y => F.R F.base (F.star a) y)
      (fun _ => False) (fun _ => False) (up _) (fun _ => id) (fun _ => id))) a
      (fun _ z hz hp hq => hno ?_) (F.base_refl _)
    have hza := F.star_anti hq
    rw [F.star_star, F.star_star] at hza
    exact F.mono_right hza (F.anti_mid hp hz)
  | excludedMiddle =>
    exact (h (valuation₃ F (fun y => F.R F.base (F.star F.base) y) (fun _ => False)
      (fun _ => False) (up _) (fun _ => id) (fun _ => id))).elim id
      fun hn => absurd (F.base_refl _) hn
  | conjunctiveAssertion =>
    intro a
    exact holds_base_imp_iff.mp (h (valuation₃ F (fun y => F.R F.base a y) (fun y => F.R a a y)
      (fun _ => False) (up a) F.mono_right (fun _ => id))) a
      ⟨F.base_refl a, fun _ _ hy ha => F.anti_mid ha hy⟩
  | mingle =>
    intro a b c hc
    exact holds_base_imp_iff.mp (h (valuation₃ F (fun y => F.R F.base a y ∨ F.R F.base b y)
      (fun _ => False) (fun _ => False) (fun hab => Or.imp (up a hab) (up b hab)) (fun _ => id)
      (fun _ => id))) a (.inl (F.base_refl a)) b c hc (.inr (F.base_refl b))
  | weakening =>
    intro a b c hc
    exact holds_base_imp_iff.mp (h (valuation₃ F (fun y => F.R F.base a y) (fun _ => True)
      (fun _ => False) (up a) (fun _ => id) (fun _ => id))) a (F.base_refl a) b c hc trivial

/-! ### Routley and Meyer's postulates for R -/

section RoutleyMeyer

variable (base : W) (R : W → W → W → Prop) (star : W → W)
  (p₁ : ∀ a, R base a a) (p₂ : ∀ a, R a a a)
  (p₃ : ∀ a b c d, (∃ x, R a b x ∧ R x c d) → ∃ x, R a c x ∧ R x b d)
  (p₄ : ∀ a b c, (∃ x, R base a x ∧ R x b c) → R a b c)
  (p₅ : ∀ a b c, R a b c → R a (star c) (star b)) (p₆ : ∀ a, star (star a) = a)
include p₁ p₃ p₄

/-- Under these postulates `R` is symmetric in its first two places. -/
theorem Frame.comm_of_postulates {a b c : W} (h : R a b c) : R b a c :=
  p₄ b a c (p₃ base a b c ⟨a, p₁ a, h⟩)

/-- The frames of Routley and Meyer (1973) for the logic R. With `R² a b c d` for
`∃ x, R a b x ∧ R x c d`, the postulates are: `R 0 a a`; `R a a a`; `R² a b c d` implies
`R² a c b d`; `R² 0 a b c` implies `R a b c`; `R a b c` implies `R a c* b*`; and `a** = a`. The
second one is not needed for a frame, but `Frame.condition_ofRoutleyMeyer` uses it. -/
def Frame.ofRoutleyMeyer : Frame W where
  base := base
  R := R
  star := star
  base_refl := p₁
  star_star := p₆
  star_anti := p₅ _ _ _
  anti_left h h' := p₄ _ _ _ ⟨_, h, h'⟩
  anti_mid h h' :=
    have comm {a b c : W} : R a b c → R b a c := comm_of_postulates base R p₁ p₃ p₄
    comm (p₄ _ _ _ ⟨_, h, comm h'⟩)
  mono_right {a b c d} h h' := by
    have comm {a b c : W} : R a b c → R b a c := comm_of_postulates base R p₁ p₃ p₄
    simpa only [p₆] using p₅ _ _ _ (comm (p₄ _ _ _ ⟨_, p₅ _ _ _ h, comm (p₅ _ _ _ h')⟩))

include p₂ p₅ p₆

/-- The frames of Routley and Meyer satisfy the conditions of all theorem schemes of R. -/
theorem Frame.condition_ofRoutleyMeyer {s : Scheme} (h₁ : s ≠ .mingle) (h₂ : s ≠ .weakening) :
    s.Condition (Frame.ofRoutleyMeyer base R star p₁ p₃ p₄ p₅ p₆) := by
  have comm {a b c : W} : R a b c → R b a c := Frame.comm_of_postulates base R p₁ p₃ p₄
  have pasch {a b c d x : W} (h : R a b x) (h' : R x c d) : ∃ x, R a c x ∧ R x b d :=
    p₃ a b c d ⟨x, h, h'⟩
  have contr {a b c : W} (h : R a b c) : ∃ x, R a b x ∧ R x b c := by
    obtain ⟨x, hx, hc⟩ := pasch (p₂ b) (comm h)
    exact ⟨x, comm hx, hc⟩
  cases s with
  | prefixing =>
    rintro a b c d ⟨x, hx, hd⟩
    obtain ⟨y, hy, hd⟩ := pasch (comm hx) hd
    exact ⟨y, hy, comm hd⟩
  | suffixing =>
    rintro a b c d ⟨x, hx, hd⟩
    obtain ⟨y, hy, hd⟩ := pasch hx hd
    exact ⟨y, hy, comm hd⟩
  | contraction => exact fun a b c h => contr h
  | assertion => exact fun a b c h => comm h
  | permutation => rintro a b c d ⟨x, hx, hd⟩; exact pasch hx hd
  | contraposition => exact p₅
  | reductio =>
    intro a
    have h := p₅ _ _ _ (p₂ (star a))
    rw [p₆] at h
    exact comm h
  | excludedMiddle =>
    have h := p₅ _ _ _ (p₂ (star base))
    rw [p₆] at h
    exact comm h
  | conjunctiveAssertion => exact p₂
  | mingle => exact absurd rfl h₁
  | weakening => exact absurd rfl h₂

end RoutleyMeyer

/-- R is sound for all frames that satisfy the conditions of contraposition, suffixing, assertion
and contraction. -/
theorem ProvableR.valid {φ : Formula Atom} (h : ProvableR φ) {F : Frame W}
    (hF : ∀ s ∈ Scheme.R, s.Condition F) : F.Valid φ :=
  (provable_R_iff.mpr h).valid hF

/-! ### Finite frames -/

section Decidable

variable [Fintype W] [DecidableEq W] (F : Frame W) [∀ a b c, Decidable (F.R a b c)]

/-- Truth at a point of a finite model can be computed. -/
instance decidableHolds (V : F.Valuation Atom) [∀ a p, Decidable (V.holds a p)] (a : W) :
    (φ : Formula Atom) → Decidable (F.Holds V a φ)
  | .atom p => inferInstanceAs (Decidable (V.holds a p))
  | ∼φ => have := decidableHolds V (F.star a) φ
    inferInstanceAs (Decidable (¬ _))
  | φ ⋏ ψ => have := decidableHolds V a φ; have := decidableHolds V a ψ
    inferInstanceAs (Decidable (_ ∧ _))
  | φ ⋎ ψ => have := decidableHolds V a φ; have := decidableHolds V a ψ
    inferInstanceAs (Decidable (_ ∨ _))
  | φ ⇒ ψ => have := fun b => decidableHolds V b φ; have := fun c => decidableHolds V c ψ
    inferInstanceAs (Decidable (∀ b c, F.R a b c → F.Holds V b φ → F.Holds V c ψ))

/-- The condition of a scheme can be checked on a finite frame. -/
instance decidableCondition : (s : Scheme) → Decidable (s.Condition F)
  | .prefixing => inferInstanceAs (Decidable (∀ _ _ _ _, _ → _))
  | .suffixing => inferInstanceAs (Decidable (∀ _ _ _ _, _ → _))
  | .contraction => inferInstanceAs (Decidable (∀ _ _ _, _ → _))
  | .assertion => inferInstanceAs (Decidable (∀ _ _ _, _ → _))
  | .permutation => inferInstanceAs (Decidable (∀ _ _ _ _, _ → _))
  | .contraposition => inferInstanceAs (Decidable (∀ _ _ _, _ → _))
  | .reductio => inferInstanceAs (Decidable (∀ a, F.R a _ a))
  | .excludedMiddle => inferInstanceAs (Decidable (F.R _ _ _))
  | .conjunctiveAssertion => inferInstanceAs (Decidable (∀ a, F.R a a a))
  | .mingle => inferInstanceAs (Decidable (∀ _ _ _, _ → _ ∨ _))
  | .weakening => inferInstanceAs (Decidable (∀ _ _ _, _ → _))

end Decidable

end RelevantLogic
