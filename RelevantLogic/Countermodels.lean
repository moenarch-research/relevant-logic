/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import RelevantLogic.Frame
public import RelevantLogic.VariableSharing

/-!
# Countermodels

The paradoxes of implication are not theorems of R. Here they are refuted on frames with two points,
which are small enough to be checked by computation. Soundness then shows that the formulas cannot
be proved.

## Main results

* `ProvableR.not_weakening`, `ProvableR.not_explosion`, `ProvableR.not_irrelevant_identity`: the
  formulas `p ⇒ (q ⇒ p)`, `p ⋏ ∼p ⇒ q` and `p ⇒ (q ⇒ q)` are not theorems of R. One frame refutes
  all three.
* `ProvableR.not_disjunctiveSyllogism`: nor is `(p ⋎ q) ⋏ ∼p ⇒ q`.
* `ProvableR.not_mingle`: nor is `p ⇒ (p ⇒ p)`. Antecedent and consequent share an atom here, so
  variable sharing is necessary but not sufficient for being a theorem of R.
* `Provable.not_scheme_B`: none of the additional schemes is a theorem scheme of B.
* `Provable.not_contraction_RW`, `Provable.not_contraposition`, `Provable.not_assertion`: each of
  contraction, contraposition and assertion is independent of the other axioms of R.
-/

@[expose] public section

namespace RelevantLogic

open Scheme

/-- A frame refutes a scheme for three different atoms if it violates the condition of the scheme.
So the scheme cannot be proved from schemes whose conditions the frame satisfies. -/
theorem Provable.not_inst {W : Type*} (F : Frame W) {S : Set Scheme} {s : Scheme}
    (hS : ∀ s ∈ S, s.Condition F) (hs : ¬ s.Condition F) :
    ¬ Provable S (s.inst (.atom 0) (.atom 1) (.atom 2) : Formula (Fin 3)) :=
  fun h => hs (Scheme.valid_iff_condition.mp (h.valid hS))

/-! ### A frame for R that refutes the paradoxes -/

/-- A frame for R with the base point `false`, whose star is `true`. All triples are related except
`false, false, true`. In the order of the frame `true` lies below `false`. -/
def paradoxFrame : Frame Bool where
  base := false
  R a b c := (a || b || !c) = true
  star := not
  base_refl := by decide
  star_star := by decide
  star_anti := by decide
  anti_left := by decide
  anti_mid := by decide
  mono_right := by decide

instance (a b c : Bool) : Decidable (paradoxFrame.R a b c) :=
  inferInstanceAs (Decidable ((a || b || !c) = true))

/-- The frame satisfies the conditions of all schemes except weakening. In particular it is a frame
for R, and even for R with mingle. -/
theorem paradoxFrame_condition : ∀ s, s ≠ weakening → s.Condition paradoxFrame
  | weakening, h => absurd rfl h
  | prefixing, _ | suffixing, _ | contraction, _ | assertion, _ | permutation, _
  | contraposition, _ | reductio, _ | excludedMiddle, _ | conjunctiveAssertion, _ | mingle, _ => by
    decide

/-- Two atoms on `paradoxFrame`. The first one holds at the base point `false` if `p₀` or `p₁` is
true, and at the other point `true` if `p₁` is. The second one does the same with `q₀` and `q₁`. -/
def paradoxValuation (p₀ p₁ q₀ q₁ : Bool) : paradoxFrame.Valuation (Fin 2) where
  holds a p := (if p = 0 then p₁ || (p₀ && !a) else q₁ || (q₀ && !a)) = true
  mono := by revert p₀ p₁ q₀ q₁; decide

instance (p₀ p₁ q₀ q₁ a : Bool) (p : Fin 2) :
    Decidable ((paradoxValuation p₀ p₁ q₀ q₁).holds a p) :=
  inferInstanceAs (Decidable (_ = true))

namespace ProvableR

/-- Validity on `paradoxFrame` for formulas with two atoms. -/
private theorem holds_paradoxFrame {φ : Formula (Fin 2)} (h : ProvableR φ)
    (V : paradoxFrame.Valuation (Fin 2)) : paradoxFrame.Holds V false φ :=
  h.valid (fun s hs => paradoxFrame_condition s (by rintro rfl; simp [Scheme.R] at hs)) V

/-- The positive paradox `p ⇒ (q ⇒ p)` is not a theorem of R. -/
theorem not_weakening : ¬ ProvableR (.atom 0 ⇒ .atom 1 ⇒ .atom 0 : Formula (Fin 2)) := fun h =>
  absurd (h.holds_paradoxFrame (paradoxValuation true false true true)) (by decide)

/-- A contradiction does not imply everything: `p ⋏ ∼p ⇒ q` is not a theorem of R. -/
theorem not_explosion : ¬ ProvableR (.atom 0 ⋏ ∼(.atom 0) ⇒ .atom 1 : Formula (Fin 2)) := fun h =>
  absurd (h.holds_paradoxFrame (paradoxValuation true false false false)) (by decide)

/-- A theorem is not implied by everything: `p ⇒ (q ⇒ q)` is not a theorem of R. -/
theorem not_irrelevant_identity :
    ¬ ProvableR (.atom 0 ⇒ .atom 1 ⇒ .atom 1 : Formula (Fin 2)) := fun h =>
  absurd (h.holds_paradoxFrame (paradoxValuation true true true false)) (by decide)

/-- Disjunctive syllogism `(p ⋎ q) ⋏ ∼p ⇒ q` is not a theorem of R. -/
theorem not_disjunctiveSyllogism : ¬ ProvableR
    ((.atom 0 ⋎ .atom 1) ⋏ ∼(.atom 0) ⇒ .atom 1 : Formula (Fin 2)) := fun h =>
  absurd (h.holds_paradoxFrame (paradoxValuation true false false false)) (by decide)

end ProvableR

/-! ### Independence of schemes -/

/-- A frame for R that violates the condition of mingle: the triples in which exactly one point is
`true` are left out, and the star is the identity. -/
def mingleFrame : Frame Bool where
  base := false
  R a b c := (a ^^ b ^^ c) = true → (a && b && c) = true
  star := id
  base_refl := by decide
  star_star := by decide
  star_anti := by decide
  anti_left := by decide
  anti_mid := by decide
  mono_right := by decide

instance (a b c : Bool) : Decidable (mingleFrame.R a b c) :=
  inferInstanceAs (Decidable (_ → _))

/-- `p ⇒ (p ⇒ p)` is not a theorem of R. -/
theorem ProvableR.not_mingle : ¬ ProvableR (.atom 0 ⇒ .atom 0 ⇒ .atom 0 : Formula (Fin 3)) :=
  fun h => Provable.not_inst (s := mingle) mingleFrame
    (by simp only [Scheme.R, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
        decide) (by decide) (provable_R_iff.mpr h)

/-- A frame for B on which no additional scheme is valid. -/
def basicFrame : Frame Bool where
  base := false
  R a b c := if a then c = false else b = c
  star := not
  base_refl := by decide
  star_star := by decide
  star_anti := by decide
  anti_left := by decide
  anti_mid := by decide
  mono_right := by decide

instance (a b c : Bool) : Decidable (basicFrame.R a b c) :=
  inferInstanceAs (Decidable (if a then c = false else b = c))

/-- None of the additional schemes is a theorem scheme of the basic system B. -/
theorem Provable.not_scheme_B (s : Scheme) :
    ¬ Provable Scheme.B (s.inst (.atom 0) (.atom 1) (.atom 2) : Formula (Fin 3)) :=
  not_inst basicFrame (by simp [Scheme.B]) (by cases s <;> decide)

/-- A frame for R without contraction. -/
def contractionFrame : Frame Bool where
  base := false
  R a b c := (a && b) = false ∧ ((a || b) = true → c = true)
  star := not
  base_refl := by decide
  star_star := by decide
  star_anti := by decide
  anti_left := by decide
  anti_mid := by decide
  mono_right := by decide

instance (a b c : Bool) : Decidable (contractionFrame.R a b c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Contraction is not a theorem scheme of RW, which has the other axioms of R. -/
theorem Provable.not_contraction_RW : ¬ Provable Scheme.RW
    ((.atom 0 ⇒ .atom 0 ⇒ .atom 1) ⇒ (.atom 0 ⇒ .atom 1) : Formula (Fin 3)) :=
  not_inst (s := contraction) contractionFrame
    (by simp only [Scheme.RW, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
          forall_eq]
        decide) (by decide)

/-- A frame on which contraposition is not valid. -/
def contrapositionFrame : Frame Bool where
  base := false
  R a b c := (a || b) = c
  star := id
  base_refl := by decide
  star_star := by decide
  star_anti := by decide
  anti_left := by decide
  anti_mid := by decide
  mono_right := by decide

instance (a b c : Bool) : Decidable (contrapositionFrame.R a b c) :=
  inferInstanceAs (Decidable ((a || b) = c))

/-- Contraposition does not follow from the other axioms of R and the basic system. -/
theorem Provable.not_contraposition : ¬ Provable {suffixing, assertion, contraction}
    ((.atom 0 ⇒ ∼(.atom 1)) ⇒ (.atom 1 ⇒ ∼(.atom 0)) : Formula (Fin 3)) :=
  not_inst (s := contraposition) contrapositionFrame
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
        decide) (by decide)

/-- A frame on which assertion is not valid. -/
def assertionFrame : Frame Bool where
  base := false
  R a b c := b = c ∧ (a = true → b = true)
  star := id
  base_refl := by decide
  star_star := by decide
  star_anti := by decide
  anti_left := by decide
  anti_mid := by decide
  mono_right := by decide

instance (a b c : Bool) : Decidable (assertionFrame.R a b c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Assertion does not follow from the other axioms of R and the basic system. -/
theorem Provable.not_assertion : ¬ Provable {contraposition, suffixing, contraction}
    (.atom 0 ⇒ (.atom 0 ⇒ .atom 1) ⇒ .atom 1 : Formula (Fin 3)) :=
  not_inst (s := assertion) assertionFrame
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
        decide) (by decide)

end RelevantLogic
