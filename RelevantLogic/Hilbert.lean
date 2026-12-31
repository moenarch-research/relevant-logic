/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Insert

/-!
# Hilbert systems from B to R

The language has negation, conjunction, disjunction and implication, all of them primitive.

`Provable S` is the basic relevant logic B extended by a set `S` of axiom schemes. The
axioms and rules of B are those of G. Priest, *An Introduction to Non-Classical Logic* (2nd ed.
2008), ch. 10; they go back to R. Routley and R. K. Meyer. The rules of B turn a provable
implication into another provable implication, and they are weaker than the corresponding axiom
schemes.

`ProvableR` is the logic R of A. R. Anderson and N. D. Belnap, *Entailment*, vol. 1 (1975), with its
usual axioms and with modus ponens and adjunction as the only rules. The two descriptions of R agree
by `provable_R_iff`.

## Main results

* `ProvableR.permutation`, `ProvableR.prefixing`, `ProvableR.contraction`, `ProvableR.reductio`,
  `ProvableR.excludedMiddle`, `ProvableR.conjunctiveAssertion`: theorems of R.
* `provable_R_iff`: R is the extension of B by suffixing, contraction, assertion and
  contraposition.
* `Provable.mono`, `Provable.of_schemes`: comparison of extensions of B.
-/

@[expose] public section

namespace RelevantLogic

universe u

/-- Formulas of propositional relevant logic. -/
inductive Formula (Atom : Type u) : Type u where
  /-- An atomic formula. -/
  | atom (a : Atom) : Formula Atom
  /-- Negation. -/
  | neg (φ : Formula Atom) : Formula Atom
  /-- Extensional conjunction. -/
  | conj (φ ψ : Formula Atom) : Formula Atom
  /-- Extensional disjunction. -/
  | disj (φ ψ : Formula Atom) : Formula Atom
  /-- Relevant implication. -/
  | imp (φ ψ : Formula Atom) : Formula Atom
  deriving DecidableEq, Repr

@[inherit_doc] scoped prefix:75 "∼" => Formula.neg
@[inherit_doc] scoped infixl:69 " ⋏ " => Formula.conj
@[inherit_doc] scoped infixl:68 " ⋎ " => Formula.disj
@[inherit_doc] scoped infixr:60 " ⇒ " => Formula.imp

variable {Atom : Type u}

/-- Axiom schemes that can be added to the basic system. -/
inductive Scheme where
  /-- `(φ ⇒ ψ) ⇒ (χ ⇒ φ) ⇒ (χ ⇒ ψ)` -/
  | prefixing
  /-- `(φ ⇒ ψ) ⇒ (ψ ⇒ χ) ⇒ (φ ⇒ χ)` -/
  | suffixing
  /-- `(φ ⇒ φ ⇒ ψ) ⇒ (φ ⇒ ψ)` -/
  | contraction
  /-- `φ ⇒ (φ ⇒ ψ) ⇒ ψ` -/
  | assertion
  /-- `(φ ⇒ ψ ⇒ χ) ⇒ (ψ ⇒ φ ⇒ χ)` -/
  | permutation
  /-- `(φ ⇒ ∼ψ) ⇒ (ψ ⇒ ∼φ)` -/
  | contraposition
  /-- `(φ ⇒ ∼φ) ⇒ ∼φ` -/
  | reductio
  /-- `φ ⋎ ∼φ` -/
  | excludedMiddle
  /-- `φ ⋏ (φ ⇒ ψ) ⇒ ψ` -/
  | conjunctiveAssertion
  /-- `φ ⇒ φ ⇒ φ`, which holds in R-mingle but not in R -/
  | mingle
  /-- `φ ⇒ ψ ⇒ φ`, the positive paradox, which no relevant logic has -/
  | weakening
  deriving DecidableEq, Repr

/-- The instance of a scheme for three given formulas. Schemes with fewer than three letters ignore
the others. -/
def Scheme.inst : Scheme → Formula Atom → Formula Atom → Formula Atom → Formula Atom
  | prefixing, φ, ψ, χ => (φ ⇒ ψ) ⇒ (χ ⇒ φ) ⇒ (χ ⇒ ψ)
  | suffixing, φ, ψ, χ => (φ ⇒ ψ) ⇒ (ψ ⇒ χ) ⇒ (φ ⇒ χ)
  | contraction, φ, ψ, _ => (φ ⇒ φ ⇒ ψ) ⇒ (φ ⇒ ψ)
  | assertion, φ, ψ, _ => φ ⇒ (φ ⇒ ψ) ⇒ ψ
  | permutation, φ, ψ, χ => (φ ⇒ ψ ⇒ χ) ⇒ (ψ ⇒ φ ⇒ χ)
  | contraposition, φ, ψ, _ => (φ ⇒ ∼ψ) ⇒ (ψ ⇒ ∼φ)
  | reductio, φ, _, _ => (φ ⇒ ∼φ) ⇒ ∼φ
  | excludedMiddle, φ, _, _ => φ ⋎ ∼φ
  | conjunctiveAssertion, φ, ψ, _ => φ ⋏ (φ ⇒ ψ) ⇒ ψ
  | mingle, φ, _, _ => φ ⇒ φ ⇒ φ
  | weakening, φ, ψ, _ => φ ⇒ ψ ⇒ φ

/-- Provability in the basic relevant logic B extended by the schemes in `S`. -/
inductive Provable (S : Set Scheme) : Formula Atom → Prop
  /-- Every formula implies itself. -/
  | identity (φ : Formula Atom) : Provable S (φ ⇒ φ)
  /-- Left conjunction elimination. -/
  | conjLeft (φ ψ : Formula Atom) : Provable S (φ ⋏ ψ ⇒ φ)
  /-- Right conjunction elimination. -/
  | conjRight (φ ψ : Formula Atom) : Provable S (φ ⋏ ψ ⇒ ψ)
  /-- Conjunction introduction in the consequent. -/
  | conjIntro (φ ψ χ : Formula Atom) : Provable S ((φ ⇒ ψ) ⋏ (φ ⇒ χ) ⇒ (φ ⇒ ψ ⋏ χ))
  /-- Left disjunction introduction. -/
  | disjLeft (φ ψ : Formula Atom) : Provable S (φ ⇒ φ ⋎ ψ)
  /-- Right disjunction introduction. -/
  | disjRight (φ ψ : Formula Atom) : Provable S (ψ ⇒ φ ⋎ ψ)
  /-- Disjunction elimination in the antecedent. -/
  | disjElim (φ ψ χ : Formula Atom) : Provable S ((φ ⇒ χ) ⋏ (ψ ⇒ χ) ⇒ (φ ⋎ ψ ⇒ χ))
  /-- Distribution of conjunction over disjunction. -/
  | distrib (φ ψ χ : Formula Atom) : Provable S (φ ⋏ (ψ ⋎ χ) ⇒ φ ⋏ ψ ⋎ φ ⋏ χ)
  /-- Double negation elimination. -/
  | negNeg (φ : Formula Atom) : Provable S (∼∼φ ⇒ φ)
  /-- The additional schemes. -/
  | scheme {s : Scheme} (hs : s ∈ S) (φ ψ χ : Formula Atom) : Provable S (s.inst φ ψ χ)
  /-- Modus ponens. -/
  | mp {φ ψ : Formula Atom} : Provable S (φ ⇒ ψ) → Provable S φ → Provable S ψ
  /-- Adjunction. -/
  | adj {φ ψ : Formula Atom} : Provable S φ → Provable S ψ → Provable S (φ ⋏ ψ)
  /-- Rule prefixing. -/
  | prefix {φ ψ : Formula Atom} (χ : Formula Atom) :
      Provable S (φ ⇒ ψ) → Provable S ((χ ⇒ φ) ⇒ (χ ⇒ ψ))
  /-- Rule suffixing. -/
  | suffix {φ ψ : Formula Atom} (χ : Formula Atom) :
      Provable S (φ ⇒ ψ) → Provable S ((ψ ⇒ χ) ⇒ (φ ⇒ χ))
  /-- Rule contraposition. -/
  | contrapose {φ ψ : Formula Atom} : Provable S (φ ⇒ ∼ψ) → Provable S (ψ ⇒ ∼φ)

namespace Scheme

/-- The basic system B has no additional scheme. -/
def B : Set Scheme := ∅

/-- DW is B with contraposition as an axiom. -/
def DW : Set Scheme := {contraposition}

/-- TW has contraposition, prefixing and suffixing as axioms. -/
def TW : Set Scheme := {contraposition, prefixing, suffixing}

/-- RW is R without contraction. -/
def RW : Set Scheme := {contraposition, suffixing, assertion}

/-- T is the logic of ticket entailment. -/
def T : Set Scheme := {contraposition, prefixing, suffixing, contraction, reductio}

/-- R, the logic of relevant implication. -/
def R : Set Scheme := {contraposition, suffixing, assertion, contraction}

/-- RM is R with the mingle axiom. -/
def RM : Set Scheme := {contraposition, suffixing, assertion, contraction, mingle}

end Scheme

namespace Provable

variable {S S' : Set Scheme} {φ ψ χ : Formula Atom}

/-- If the additional schemes of `S` are theorem schemes of `S'`, then all theorems of `S` are
theorems of `S'`. -/
theorem of_schemes (h : ∀ s ∈ S, ∀ φ ψ χ : Formula Atom, Provable S' (s.inst φ ψ χ))
    (hφ : Provable S φ) : Provable S' φ := by
  induction hφ with
  | identity => exact identity _
  | conjLeft => exact conjLeft _ _
  | conjRight => exact conjRight _ _
  | conjIntro => exact conjIntro _ _ _
  | disjLeft => exact disjLeft _ _
  | disjRight => exact disjRight _ _
  | disjElim => exact disjElim _ _ _
  | distrib => exact distrib _ _ _
  | negNeg => exact negNeg _
  | scheme hs => exact h _ hs _ _ _
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | adj _ _ ih₁ ih₂ => exact ih₁.adj ih₂
  | «prefix» χ _ ih => exact ih.prefix χ
  | suffix χ _ ih => exact ih.suffix χ
  | contrapose _ ih => exact ih.contrapose

/-- More schemes prove more. -/
theorem mono (hS : S ⊆ S') (h : Provable S φ) : Provable S' φ :=
  h.of_schemes fun _ hs => scheme (hS hs)

/-- Provable implications can be chained, already in B. -/
theorem trans (h₁ : Provable S (φ ⇒ ψ)) (h₂ : Provable S (ψ ⇒ χ)) : Provable S (φ ⇒ χ) :=
  (h₁.suffix χ).mp h₂

/-- Double negation introduction, already in B. -/
theorem negNegIntro (φ : Formula Atom) : Provable S (φ ⇒ ∼∼φ) := (identity (∼φ)).contrapose

/-- A provable implication can be contraposed, already in B. -/
theorem neg_imp_neg (h : Provable S (φ ⇒ ψ)) : Provable S (∼ψ ⇒ ∼φ) :=
  (h.trans (negNegIntro ψ)).contrapose

/-- One of De Morgan's laws, already in B. -/
theorem neg_disj (φ ψ : Formula Atom) : Provable S (∼(φ ⋎ ψ) ⇒ ∼φ ⋏ ∼ψ) :=
  (conjIntro _ _ _).mp (adj (disjLeft φ ψ).neg_imp_neg (disjRight φ ψ).neg_imp_neg)

end Provable

/-! ### The logic R of Anderson and Belnap -/

/-- Provability in the logic R, with the axioms of Anderson and Belnap. The only rules are modus
ponens and adjunction. -/
inductive ProvableR : Formula Atom → Prop
  /-- Identity. -/
  | identity (φ : Formula Atom) : ProvableR (φ ⇒ φ)
  /-- Suffixing. -/
  | suffixing (φ ψ χ : Formula Atom) : ProvableR ((φ ⇒ ψ) ⇒ (ψ ⇒ χ) ⇒ (φ ⇒ χ))
  /-- Assertion. -/
  | assertion (φ ψ : Formula Atom) : ProvableR (φ ⇒ (φ ⇒ ψ) ⇒ ψ)
  /-- Contraction. -/
  | contraction (φ ψ : Formula Atom) : ProvableR ((φ ⇒ φ ⇒ ψ) ⇒ (φ ⇒ ψ))
  /-- Left conjunction elimination. -/
  | conjLeft (φ ψ : Formula Atom) : ProvableR (φ ⋏ ψ ⇒ φ)
  /-- Right conjunction elimination. -/
  | conjRight (φ ψ : Formula Atom) : ProvableR (φ ⋏ ψ ⇒ ψ)
  /-- Conjunction introduction in the consequent. -/
  | conjIntro (φ ψ χ : Formula Atom) : ProvableR ((φ ⇒ ψ) ⋏ (φ ⇒ χ) ⇒ (φ ⇒ ψ ⋏ χ))
  /-- Left disjunction introduction. -/
  | disjLeft (φ ψ : Formula Atom) : ProvableR (φ ⇒ φ ⋎ ψ)
  /-- Right disjunction introduction. -/
  | disjRight (φ ψ : Formula Atom) : ProvableR (ψ ⇒ φ ⋎ ψ)
  /-- Disjunction elimination in the antecedent. -/
  | disjElim (φ ψ χ : Formula Atom) : ProvableR ((φ ⇒ χ) ⋏ (ψ ⇒ χ) ⇒ (φ ⋎ ψ ⇒ χ))
  /-- Distribution of conjunction over disjunction. -/
  | distrib (φ ψ χ : Formula Atom) : ProvableR (φ ⋏ (ψ ⋎ χ) ⇒ φ ⋏ ψ ⋎ φ ⋏ χ)
  /-- Contraposition. -/
  | contraposition (φ ψ : Formula Atom) : ProvableR ((φ ⇒ ∼ψ) ⇒ (ψ ⇒ ∼φ))
  /-- Double negation elimination. -/
  | negNeg (φ : Formula Atom) : ProvableR (∼∼φ ⇒ φ)
  /-- Modus ponens. -/
  | mp {φ ψ : Formula Atom} : ProvableR (φ ⇒ ψ) → ProvableR φ → ProvableR ψ
  /-- Adjunction. -/
  | adj {φ ψ : Formula Atom} : ProvableR φ → ProvableR ψ → ProvableR (φ ⋏ ψ)

namespace ProvableR

variable {φ ψ χ : Formula Atom}

/-- Provable implications can be chained. -/
theorem trans (h₁ : ProvableR (φ ⇒ ψ)) (h₂ : ProvableR (ψ ⇒ χ)) : ProvableR (φ ⇒ χ) :=
  ((suffixing φ ψ χ).mp h₁).mp h₂

/-- Permutation: the order of two antecedents does not matter. -/
theorem permutation (φ ψ χ : Formula Atom) : ProvableR ((φ ⇒ ψ ⇒ χ) ⇒ (ψ ⇒ φ ⇒ χ)) :=
  (suffixing φ (ψ ⇒ χ) χ).trans ((suffixing ψ ((ψ ⇒ χ) ⇒ χ) (φ ⇒ χ)).mp (assertion ψ χ))

/-- Permutation as a rule. -/
theorem perm (h : ProvableR (φ ⇒ ψ ⇒ χ)) : ProvableR (ψ ⇒ φ ⇒ χ) := (permutation φ ψ χ).mp h

/-- Prefixing. -/
theorem prefixing (φ ψ χ : Formula Atom) : ProvableR ((φ ⇒ ψ) ⇒ (χ ⇒ φ) ⇒ (χ ⇒ ψ)) :=
  (suffixing χ φ ψ).perm

/-- Double negation introduction. -/
theorem negNegIntro (φ : Formula Atom) : ProvableR (φ ⇒ ∼∼φ) :=
  (contraposition (∼φ) φ).mp (identity (∼φ))

/-- Reductio: what implies its own negation is false. -/
theorem reductio (φ : Formula Atom) : ProvableR ((φ ⇒ ∼φ) ⇒ ∼φ) := by
  have h : ProvableR (φ ⇒ φ ⇒ ∼(φ ⇒ ∼φ)) := (assertion φ (∼φ)).trans (contraposition _ φ)
  exact (contraposition φ _).mp ((contraction _ _).mp h)

/-- Excluded middle is a theorem of R. -/
theorem excludedMiddle (φ : Formula Atom) : ProvableR (φ ⋎ ∼φ) := by
  have contra {φ ψ : Formula Atom} (h : ProvableR (φ ⇒ ψ)) : ProvableR (∼ψ ⇒ ∼φ) :=
    (contraposition φ (∼ψ)).mp (h.trans (negNegIntro ψ))
  -- The denial of excluded middle implies `∼φ`, and so excluded middle itself.
  have h : ProvableR (∼(φ ⋎ ∼φ) ⇒ φ ⋎ ∼φ) := (contra (disjLeft _ _)).trans (disjRight _ _)
  exact (negNeg _).mp ((reductio _).mp (h.trans (negNegIntro _)))

/-- Modus ponens with a conjunction as antecedent. -/
theorem conjunctiveAssertion (φ ψ : Formula Atom) : ProvableR (φ ⋏ (φ ⇒ ψ) ⇒ ψ) := by
  have h : ProvableR (φ ⇒ φ ⋏ (φ ⇒ ψ) ⇒ ψ) := (conjRight φ (φ ⇒ ψ)).perm
  exact (contraction _ _).mp ((conjLeft φ (φ ⇒ ψ)).trans h)

/-- All schemes other than mingle and weakening are theorem schemes of R. -/
theorem of_scheme {s : Scheme} (h₁ : s ≠ .mingle) (h₂ : s ≠ .weakening) (φ ψ χ : Formula Atom) :
    ProvableR (s.inst φ ψ χ) := by
  cases s with
  | prefixing => exact prefixing _ _ _
  | suffixing => exact suffixing _ _ _
  | contraction => exact contraction _ _
  | assertion => exact assertion _ _
  | permutation => exact permutation _ _ _
  | contraposition => exact contraposition _ _
  | reductio => exact reductio _
  | excludedMiddle => exact excludedMiddle _
  | conjunctiveAssertion => exact conjunctiveAssertion _ _
  | mingle => exact absurd rfl h₁
  | weakening => exact absurd rfl h₂

end ProvableR

/-- A theorem of an extension of B is a theorem of R, unless the extension uses mingle or
weakening. -/
theorem Provable.provableR {S : Set Scheme} (h₁ : .mingle ∉ S) (h₂ : .weakening ∉ S)
    {φ : Formula Atom} (h : Provable S φ) : ProvableR φ := by
  induction h with
  | identity => exact .identity _
  | conjLeft => exact .conjLeft _ _
  | conjRight => exact .conjRight _ _
  | conjIntro => exact .conjIntro _ _ _
  | disjLeft => exact .disjLeft _ _
  | disjRight => exact .disjRight _ _
  | disjElim => exact .disjElim _ _ _
  | distrib => exact .distrib _ _ _
  | negNeg => exact .negNeg _
  | scheme hs => exact .of_scheme (ne_of_mem_of_not_mem hs h₁) (ne_of_mem_of_not_mem hs h₂) _ _ _
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | adj _ _ ih₁ ih₂ => exact ih₁.adj ih₂
  | «prefix» χ _ ih => exact (ProvableR.prefixing _ _ χ).mp ih
  | suffix χ _ ih => exact (ProvableR.suffixing _ _ χ).mp ih
  | contrapose _ ih => exact (ProvableR.contraposition _ _).mp ih

/-- The extension of B by contraposition, suffixing, assertion and contraction is the logic R of
Anderson and Belnap. -/
theorem provable_R_iff {φ : Formula Atom} : Provable Scheme.R φ ↔ ProvableR φ := by
  refine ⟨Provable.provableR (by simp [Scheme.R]) (by simp [Scheme.R]), fun h => ?_⟩
  induction h with
  | identity => exact .identity _
  | suffixing φ ψ χ =>
    exact .scheme (S := Scheme.R) (s := .suffixing) (by simp [Scheme.R]) φ ψ χ
  | assertion φ ψ => exact .scheme (S := Scheme.R) (s := .assertion) (by simp [Scheme.R]) φ ψ φ
  | contraction φ ψ =>
    exact .scheme (S := Scheme.R) (s := .contraction) (by simp [Scheme.R]) φ ψ φ
  | contraposition φ ψ =>
    exact .scheme (S := Scheme.R) (s := .contraposition) (by simp [Scheme.R]) φ ψ φ
  | conjLeft => exact .conjLeft _ _
  | conjRight => exact .conjRight _ _
  | conjIntro => exact .conjIntro _ _ _
  | disjLeft => exact .disjLeft _ _
  | disjRight => exact .disjRight _ _
  | disjElim => exact .disjElim _ _ _
  | distrib => exact .distrib _ _ _
  | negNeg => exact .negNeg _
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | adj _ _ ih₁ ih₂ => exact ih₁.adj ih₂

/-- The logic T of ticket entailment is contained in R. -/
theorem Provable.T_le_R {φ : Formula Atom} (h : Provable Scheme.T φ) : Provable Scheme.R φ :=
  provable_R_iff.mpr (h.provableR (by simp [Scheme.T]) (by simp [Scheme.T]))

end RelevantLogic
