/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import RelevantLogic.Hilbert
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic

/-!
# Belnap's matrix and variable sharing

A minimal demand on a relevant implication is that antecedent and consequent have something to do
with each other. N. D. Belnap, *Entailment and relevance* (1960), makes this precise: if `φ ⇒ ψ` is
a theorem, then `φ` and `ψ` share an atom. The proof uses a matrix with eight values, which is
called M₀ in A. R. Anderson and N. D. Belnap, *Entailment*, vol. 1 (1975), § 22.1.3.

The values are `-3, -2, -1, -0, +0, +1, +2, +3`, and those with a plus sign are designated.

## Main results

* `ProvableR.designated`: R is sound for the matrix. Each axiom is checked by computation over all
  assignments of the eight values.
* `ProvableR.exists_shared_atom`: variable sharing.
* `ProvableR.exists_shared_signed_atom`: the stronger form, in which the shared atom occurs with the
  same sign in antecedent and consequent.
* `Provable.exists_shared_atom`: the same for every system between B and R.
-/

@[expose] public section

namespace RelevantLogic

universe u

/-- The eight values of Belnap's matrix. -/
inductive Belnap where
  /-- `-3`, the least value -/
  | m3
  /-- `-2` -/
  | m2
  /-- `-1` -/
  | m1
  /-- `-0` -/
  | m0
  /-- `+0`, the least designated value -/
  | p0
  /-- `+1` -/
  | p1
  /-- `+2` -/
  | p2
  /-- `+3`, the greatest value -/
  | p3
  deriving DecidableEq, Repr

namespace Belnap

instance : Fintype Belnap := ⟨{m3, m2, m1, m0, p0, p1, p2, p3}, fun x => by cases x <;> decide⟩

/-- The position of a value in the rows of the tables. -/
def index : Belnap → Fin 8
  | m3 => 0 | m2 => 1 | m1 => 2 | m0 => 3 | p0 => 4 | p1 => 5 | p2 => 6 | p3 => 7

/-- Negation changes the sign. -/
def neg : Belnap → Belnap
  | m3 => p3 | m2 => p2 | m1 => p1 | m0 => p0 | p0 => m0 | p1 => m1 | p2 => m2 | p3 => m3

/-- The table of implication. The columns are in the order `-3, -2, -1, -0, +0, +1, +2, +3`. -/
def imp (x y : Belnap) : Belnap :=
  (match x with
    | m3 => ![p3, p3, p3, p3, p3, p3, p3, p3]
    | m2 => ![m3, p2, m3, p2, m3, m3, p2, p3]
    | m1 => ![m3, m3, p1, p1, m3, p1, m3, p3]
    | m0 => ![m3, m3, m3, p0, m3, m3, m3, p3]
    | p0 => ![m3, m2, m1, m0, p0, p1, p2, p3]
    | p1 => ![m3, m3, m1, m1, m3, p1, m3, p3]
    | p2 => ![m3, m2, m3, m2, m3, m3, p2, p3]
    | p3 => ![m3, m3, m3, m3, m3, m3, m3, p3]) y.index

/-- The table of conjunction, which is the meet of the lattice order. -/
def conj (x y : Belnap) : Belnap :=
  (match x with
    | m3 => ![m3, m3, m3, m3, m3, m3, m3, m3]
    | m2 => ![m3, m2, m3, m2, m3, m3, m2, m2]
    | m1 => ![m3, m3, m1, m1, m3, m1, m3, m1]
    | m0 => ![m3, m2, m1, m0, m3, m1, m2, m0]
    | p0 => ![m3, m3, m3, m3, p0, p0, p0, p0]
    | p1 => ![m3, m3, m1, m1, p0, p1, p0, p1]
    | p2 => ![m3, m2, m3, m2, p0, p0, p2, p2]
    | p3 => ![m3, m2, m1, m0, p0, p1, p2, p3]) y.index

/-- Disjunction is defined by De Morgan duality. -/
def disj (x y : Belnap) : Belnap := neg (conj (neg x) (neg y))

/-- The designated values are `+0, +1, +2, +3`. -/
def designated : Belnap → Bool
  | m3 | m2 | m1 | m0 => false
  | p0 | p1 | p2 | p3 => true

end Belnap

variable {Atom : Type u}

namespace Formula

/-- The value of a formula in Belnap's matrix. -/
def belnap (v : Atom → Belnap) : Formula Atom → Belnap
  | atom a => v a
  | ∼φ => (φ.belnap v).neg
  | φ ⋏ ψ => (φ.belnap v).conj (ψ.belnap v)
  | φ ⋎ ψ => (φ.belnap v).disj (ψ.belnap v)
  | φ ⇒ ψ => (φ.belnap v).imp (ψ.belnap v)

/-- The atoms that occur in a formula. -/
def atoms : Formula Atom → Set Atom
  | atom a => {a}
  | ∼φ => φ.atoms
  | φ ⋏ ψ => φ.atoms ∪ ψ.atoms
  | φ ⋎ ψ => φ.atoms ∪ ψ.atoms
  | φ ⇒ ψ => φ.atoms ∪ ψ.atoms

/-- The atoms that occur in a formula with a given sign. The sign `true` belongs to consequent parts
in the terminology of Anderson and Belnap, and `false` to antecedent parts. Negation and the
antecedent of an implication reverse the sign. -/
def signedAtoms : Bool → Formula Atom → Set Atom
  | true, atom a => {a}
  | false, atom _ => ∅
  | s, ∼φ => φ.signedAtoms !s
  | s, φ ⋏ ψ => φ.signedAtoms s ∪ ψ.signedAtoms s
  | s, φ ⋎ ψ => φ.signedAtoms s ∪ ψ.signedAtoms s
  | s, φ ⇒ ψ => φ.signedAtoms (!s) ∪ ψ.signedAtoms s

/-- An atom occurs in a formula iff it occurs with one of the two signs. -/
theorem mem_atoms_iff {a : Atom} {φ : Formula Atom} :
    a ∈ φ.atoms ↔ ∃ s, a ∈ φ.signedAtoms s := by
  induction φ <;>
    simp_all only [atoms, signedAtoms, Bool.exists_bool, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, Bool.not_true, Bool.not_false] <;> tauto

end Formula

open Formula

/-- R is sound for Belnap's matrix: its theorems have only designated values. -/
theorem ProvableR.designated {φ : Formula Atom} (h : ProvableR φ) (v : Atom → Belnap) :
    (φ.belnap v).designated := by
  induction h with
  | identity φ | negNeg φ =>
    simp only [belnap]; generalize φ.belnap v = x; revert x; decide
  | assertion φ ψ | contraction φ ψ | conjLeft φ ψ | conjRight φ ψ | disjLeft φ ψ
  | disjRight φ ψ | contraposition φ ψ =>
    simp only [belnap]; generalize φ.belnap v = x, ψ.belnap v = y; revert x y; decide
  | suffixing φ ψ χ | conjIntro φ ψ χ | disjElim φ ψ χ | distrib φ ψ χ =>
    simp only [belnap]; generalize φ.belnap v = x, ψ.belnap v = y, χ.belnap v = z
    revert x y z; decide
  | mp _ _ ih₁ ih₂ =>
    have key : ∀ x y : Belnap, (x.imp y).designated → x.designated → y.designated := by decide
    exact key _ _ ih₁ ih₂
  | adj _ _ ih₁ ih₂ =>
    have key : ∀ x y : Belnap, x.designated → y.designated → (x.conj y).designated := by decide
    exact key _ _ ih₁ ih₂

/-! ### Variable sharing -/

/-- Let `P true` and `P false` be sets of values that negation exchanges and that are closed under
the connectives as signs demand. If each atom has a value in `P s` for each sign `s` with which it
occurs in `φ`, then `φ` has a value in `P true`; and likewise with the signs reversed. -/
private theorem belnap_mem {P : Bool → Belnap → Bool}
    (hneg : ∀ s x, P (!s) x → P s x.neg)
    (hop : ∀ s x y, P s x → P s y → P s (x.conj y) ∧ P s (x.disj y))
    (himp : ∀ s x y, P (!s) x → P s y → P s (x.imp y)) {v : Atom → Belnap} (φ : Formula Atom) :
    ∀ s, (∀ s', ∀ a ∈ φ.signedAtoms s', P (s' == s) (v a)) → P s (φ.belnap v) := by
  induction φ with
  | atom a => exact fun s h => by simpa [belnap] using h true a rfl
  | neg φ ih =>
    refine fun s h => hneg s _ (ih (!s) fun s' a ha => ?_)
    have := h (!s') a (by simpa [signedAtoms] using ha)
    revert this; cases s <;> cases s' <;> exact id
  | conj φ ψ ih₁ ih₂ =>
    exact fun s h => (hop s _ _ (ih₁ s fun s' a ha => h s' a (by cases s' <;> exact .inl ha))
      (ih₂ s fun s' a ha => h s' a (by cases s' <;> exact .inr ha))).1
  | disj φ ψ ih₁ ih₂ =>
    exact fun s h => (hop s _ _ (ih₁ s fun s' a ha => h s' a (by cases s' <;> exact .inl ha))
      (ih₂ s fun s' a ha => h s' a (by cases s' <;> exact .inr ha))).2
  | imp φ ψ ih₁ ih₂ =>
    refine fun s h => himp s _ _ (ih₁ (!s) fun s' a ha => ?_)
      (ih₂ s fun s' a ha => h s' a (by cases s' <;> exact .inr ha))
    have := h (!s') a (by cases s' <;> exact .inl ha)
    revert this; cases s <;> cases s' <;> exact id

/-- Variable sharing with signs. If `φ ⇒ ψ` is a theorem of R, then some atom occurs in `φ` and in
`ψ` with the same sign: as a consequent part of both or as an antecedent part of both. -/
theorem ProvableR.exists_shared_signed_atom {φ ψ : Formula Atom} (h : ProvableR (φ ⇒ ψ)) :
    ∃ s a, a ∈ φ.signedAtoms s ∧ a ∈ ψ.signedAtoms s := by
  classical
  by_contra! hno
  -- Values for the atoms of `φ` come from one part of the matrix, and those of `ψ` from another.
  let P : Bool → Belnap → Bool
    | true, x => x = .m1 ∨ x = .p1 ∨ x = .p3
    | false, x => x = .m3 ∨ x = .m1 ∨ x = .p1
  let Q : Bool → Belnap → Bool
    | true, x => x = .m3 ∨ x = .m2 ∨ x = .p2
    | false, x => x = .m2 ∨ x = .p2 ∨ x = .p3
  let v : Atom → Belnap := fun a =>
    if a ∈ φ.signedAtoms true then if a ∈ ψ.signedAtoms false then .p3 else .p1
    else if a ∈ φ.signedAtoms false then if a ∈ ψ.signedAtoms true then .m3 else .p1
    else .p2
  have hP : P true (φ.belnap v) := by
    refine belnap_mem (P := P) (by decide) (by decide) (by decide) φ true fun s a ha => ?_
    have h₁ := hno s a ha
    cases s
    · by_cases h₂ : a ∈ φ.signedAtoms true
      · simp [v, P, h₁, h₂]
      · by_cases h₃ : a ∈ ψ.signedAtoms true <;> simp [v, P, ha, h₂, h₃]
    · by_cases h₃ : a ∈ ψ.signedAtoms false <;> simp [v, P, ha, h₃]
  have hQ : Q true (ψ.belnap v) := by
    refine belnap_mem (P := Q) (by decide) (by decide) (by decide) ψ true fun s a ha => ?_
    have h₁ : a ∉ φ.signedAtoms s := fun h => hno s a h ha
    cases s
    · by_cases h₂ : a ∈ φ.signedAtoms true <;> simp [v, Q, ha, h₁, h₂]
    · by_cases h₂ : a ∈ φ.signedAtoms false <;> simp [v, Q, ha, h₁, h₂]
  have key : ∀ x y, P true x → Q true y → (x.imp y).designated = false := by decide
  have := h.designated v
  rw [belnap, key _ _ hP hQ] at this
  exact absurd this (by decide)

/-- Variable sharing (Belnap 1960): if `φ ⇒ ψ` is a theorem of R, then `φ` and `ψ` have an atom in
common. -/
theorem ProvableR.exists_shared_atom {φ ψ : Formula Atom} (h : ProvableR (φ ⇒ ψ)) :
    ∃ a, a ∈ φ.atoms ∧ a ∈ ψ.atoms :=
  have ⟨s, a, h₁, h₂⟩ := h.exists_shared_signed_atom
  ⟨a, mem_atoms_iff.mpr ⟨s, h₁⟩, mem_atoms_iff.mpr ⟨s, h₂⟩⟩

/-- Variable sharing for the extensions of B that use neither mingle nor weakening. -/
theorem Provable.exists_shared_atom {S : Set Scheme} (h₁ : .mingle ∉ S) (h₂ : .weakening ∉ S)
    {φ ψ : Formula Atom} (h : Provable S (φ ⇒ ψ)) : ∃ a, a ∈ φ.atoms ∧ a ∈ ψ.atoms :=
  (h.provableR h₁ h₂).exists_shared_atom

end RelevantLogic
