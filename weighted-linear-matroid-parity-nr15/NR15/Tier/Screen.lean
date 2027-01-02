import NR15.Tier.SiteSheet
import NR15.Tier.Capture
import NR15.Tier.Book

/-! The local dictionary consists of one scalar and the arms away
from the centre. A nontrivial local basis always has strictly larger
price. This follows by testing the scalar coordinate alone. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Wedge NR53.Skew NR53.Phys NR53.Branched NR15.Root.Tags
open Finset Classical Matrix
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F} {n : ℕ}
  {j : Fin n} {f : Axis x ↪ Fin n} {price : Fin n → ℤ}
  {Y : Matrix (Fin n) (Fin n) F} {W : Fin n → Fin n → F} {a : Alt Y}
  {raw : Selection (pairs x) → Channel F (Fin n)}

def toll (x : Hand F) (V : Selection (pairs x)) :=
  ∑ i ∈ V, pairFee (selected x) (weight x) i

def erased (x : Hand F) (V : Selection (pairs x)) : Set (Axis x) := {i | i.1 ∈ V}

theorem erase_eq (x : Hand F) (B : Selection (pairs x)) :
    erased x (selected x ∆ B) = exchanged (selected x) B := by
  ext i
  simp [erased,exchanged,mem_symmDiff]

structure Screen (x : Hand F) (j : Fin n) (f : Axis x ↪ Fin n) (price : Fin n → ℤ)
    (a : Alt Y) (W : Fin n → Fin n → F) (raw : Selection (pairs x) → Channel F (Fin n)) : Prop where
  centre : j ∈ Set.range f
  blank : raw ∅ = 1
  pure : ∀ V, V ≠ ∅ →
    raw V = Tree.spoke F j (response (coord F j) (raw V))
  free : ∀ V i, response (coord F j) (raw V) i ≠ 0 → i ≠ j ∧ i ∈ Set.range f
  span : ∀ i, f i ≠ j → Tree.spoke F j (axis F (f i)) ∈ Submodule.span F (Set.range raw)
  watch : ∀ V, ∃ l : List (Fin n), l.Nodup ∧ {k | k ∈ l} = f '' erased x V ∧
    (∀ i, Origin.read j (Origin.pushWord a W l) i ≠ 0 → Origin.level price j i ≤ toll x V) ∧
    Origin.read j (raw V) = Tier.layer F (Origin.level price j) (toll x V)
      (Origin.read j (Origin.pushWord a W l))

namespace Screen
variable (q : Screen x j f price a W raw)
include q

theorem strict (V : Selection (pairs x)) (y : V ≠ ∅)
    (z : NonsingularOn Y (f '' erased x V)) : 0 < toll x V := by
  obtain ⟨l,t,e,b,h⟩ := q.watch V
  rw [← e] at z
  have nz : Origin.read j (Origin.pushWord a W l) none ≠ 0 := by
    change vac (Wedge.push (extend W) ((matrixForm a).C (term F l))) ≠ 0
    rw [vac_push]
    exact (Wire.vacuum a l t).mpr z
  have d : 0 ≤ toll x V := b none nz
  refine lt_of_le_of_ne d ?_
  intro m
  have u := congrFun h none
  change vac (raw V) = if 0 = toll x V then Origin.read j _ none else 0 at u
  rw [ite_eq_left m,q.pure V y,Tree.vac_spoke] at u
  exact nz u.symm

theorem unique (e : ↥(selected x) × Bool ≃ Fin (rows x))
    (s : Ledger.Standard (chart x) (selected x) (Y.submatrix f f) e)
    (B : Selection (pairs x)) (t : CompletePairs (chart x) B) (u : B ≠ selected x) :
    NR53.cost (weight x) (selected x) < NR53.cost (weight x) B := by
  have n : selected x ∆ B ≠ ∅ := by
    intro v
    exact u (by ext i; have q := congrArg (fun V => i ∈ V) v; simp [mem_symmDiff] at q; simp [selected]; tauto)
  have h := q.strict _ n (by
    rw [erase_eq,Wire.image_regular,s.tests]
    exact t)
  rw [toll,fee_sum] at h
  simp at h
  omega

end Screen
end NR15.Tier.Deal
