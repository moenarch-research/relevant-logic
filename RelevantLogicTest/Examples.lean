/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import RelevantLogic

/-! Worked examples. -/

namespace RelevantLogicTest

open RelevantLogic Scheme

/-! ### Derivations -/

section

variable {Atom : Type} (φ ψ χ : Formula Atom)

/-- In R the premises of an implication can be used in any order. -/
example (h : ProvableR (φ ⇒ ψ ⇒ χ)) : ProvableR (ψ ⇒ φ ⇒ χ) := h.perm

/-- Premises can be used more than once. -/
example (h : ProvableR (φ ⇒ φ ⇒ ψ)) : ProvableR (φ ⇒ ψ) := (ProvableR.contraction φ ψ).mp h

/-- Self-distribution of implication, derived in R: `(φ ⇒ ψ ⇒ χ) ⇒ (φ ⇒ ψ) ⇒ (φ ⇒ χ)`. -/
example : ProvableR ((φ ⇒ ψ ⇒ χ) ⇒ (φ ⇒ ψ) ⇒ (φ ⇒ χ)) := by
  -- `(φ ⇒ ψ) ⇒ (ψ ⇒ φ ⇒ χ) ⇒ (φ ⇒ φ ⇒ χ)`, then contraction in the consequent.
  have h₁ : ProvableR ((φ ⇒ ψ) ⇒ (ψ ⇒ φ ⇒ χ) ⇒ (φ ⇒ χ)) :=
    (ProvableR.suffixing φ ψ (φ ⇒ χ)).trans
      ((ProvableR.prefixing _ _ _).mp (ProvableR.contraction φ χ))
  exact (ProvableR.permutation φ ψ χ).trans h₁.perm

/-- Contraposition without negated consequent. -/
example : ProvableR ((φ ⇒ ψ) ⇒ (∼ψ ⇒ ∼φ)) :=
  ((ProvableR.prefixing _ _ φ).mp (ProvableR.negNegIntro ψ)).trans
    (ProvableR.contraposition φ (∼ψ))

/-- The basic system proves `φ ⋏ ψ ⇒ ψ ⋏ φ`. -/
example : Provable Scheme.B (φ ⋏ ψ ⇒ ψ ⋏ φ) :=
  (Provable.conjIntro _ _ _).mp (.adj (.conjRight φ ψ) (.conjLeft φ ψ))

/-- The converse of distribution, derived in the basic system. -/
example : Provable Scheme.B (φ ⋏ ψ ⋎ φ ⋏ χ ⇒ φ ⋏ (ψ ⋎ χ)) :=
  (Provable.disjElim _ _ _).mp (.adj
    ((Provable.conjIntro _ _ _).mp
      (.adj (.conjLeft _ _) ((Provable.conjRight _ _).trans (.disjLeft _ _))))
    ((Provable.conjIntro _ _ _).mp
      (.adj (.conjLeft _ _) ((Provable.conjRight _ _).trans (.disjRight _ _)))))

/-- The De Morgan law that fails in intuitionistic logic is a theorem of the basic system. -/
example : Provable Scheme.B (∼(φ ⋏ ψ) ⇒ ∼φ ⋎ ∼ψ) := by
  have h : Provable Scheme.B (∼(∼φ ⋎ ∼ψ) ⇒ φ ⋏ ψ) :=
    (Provable.neg_disj _ _).trans ((Provable.conjIntro _ _ _).mp
      (.adj ((Provable.conjLeft _ _).trans (.negNeg _))
        ((Provable.conjRight _ _).trans (.negNeg _))))
  exact h.neg_imp_neg.trans (.negNeg _)

/-- Excluded middle is a theorem of R. It is not one of B. -/
example : ProvableR (φ ⋎ ∼φ) ∧
    ¬ Provable Scheme.B (.atom 0 ⋎ ∼(.atom 0) : Formula (Fin 3)) :=
  ⟨.excludedMiddle φ, Provable.not_scheme_B .excludedMiddle⟩

end

/-! ### Relevance -/

/-- "If the moon is made of cheese, then it is raining or it is not raining." -/
inductive Claim
  | cheese | rain

open Claim in
example : ¬ ProvableR (.atom cheese ⇒ .atom rain ⋎ ∼(.atom rain)) := fun h => by
  obtain ⟨a, h₁, h₂⟩ := h.exists_shared_atom
  simp only [Formula.atoms, Set.mem_singleton_iff, Set.union_self] at h₁ h₂
  exact absurd (h₁.symm.trans h₂) nofun

open Claim in
/-- Sharing an atom with the wrong sign is not enough: `p ⇒ ∼p` is not a theorem. -/
example : ¬ ProvableR (.atom rain ⇒ ∼(.atom rain)) := fun h => by
  obtain ⟨s, a, h₁, h₂⟩ := h.exists_shared_signed_atom
  cases s <;> simp [Formula.signedAtoms] at h₁ h₂

/-- The signs of atoms: in `(p ⇒ q) ⋏ ∼r` the atom `q` is positive and `p` and `r` are negative. -/
example : let φ : Formula (Fin 3) := (.atom 0 ⇒ .atom 1) ⋏ ∼(.atom 2)
    φ.signedAtoms true = {1} ∧ φ.signedAtoms false = {0, 2} := by
  constructor <;> ext a <;> simp [Formula.signedAtoms, or_comm]

/-! ### The paradoxes -/

example : ¬ ProvableR (.atom 0 ⇒ .atom 1 ⇒ .atom 0 : Formula (Fin 2)) :=
  ProvableR.not_weakening

/-- The refutation of `p ⋏ ∼p ⇒ q` by hand. The base point sees `p` and, because `p` fails at the
star of the base point, also `∼p`. It does not see `q`. -/
example : let V := paradoxValuation true false false false
    paradoxFrame.Holds V false (.atom 0) ∧ paradoxFrame.Holds V false (∼(.atom 0)) ∧
      ¬ paradoxFrame.Holds V false (.atom 1) := by decide

/-- A point can also be incomplete: at the star of that point neither `p` nor `∼p` holds. -/
example : let V := paradoxValuation true false false false
    ¬ paradoxFrame.Holds V true (.atom 0) ∧ ¬ paradoxFrame.Holds V true (∼(.atom 0)) := by decide

/-- Mingle is a theorem of RM, and RM does not have the paradox `p ⇒ (q ⇒ p)` either. -/
example : Provable Scheme.RM (.atom 0 ⇒ .atom 0 ⇒ .atom 0 : Formula (Fin 3)) ∧
    ¬ Provable Scheme.RM (.atom 0 ⇒ .atom 1 ⇒ .atom 0 : Formula (Fin 3)) :=
  ⟨.scheme (s := .mingle) (by simp [Scheme.RM]) (.atom 0) (.atom 0) (.atom 0),
    Provable.not_inst (s := .weakening) paradoxFrame
      (fun s hs => paradoxFrame_condition s (by rintro rfl; simp [Scheme.RM] at hs)) (by decide)⟩

/-- `p ⋏ ∼p ⇒ q ⋎ ∼q` has no shared atom, so it is not a theorem of R. Still it holds at the base
point of `paradoxFrame` under all valuations that `paradoxValuation` describes. -/
example : ∀ p₀ p₁ q₀ q₁, paradoxFrame.Holds (paradoxValuation p₀ p₁ q₀ q₁) false
    (.atom 0 ⋏ ∼(.atom 0) ⇒ .atom 1 ⋎ ∼(.atom 1)) := by decide

end RelevantLogicTest
