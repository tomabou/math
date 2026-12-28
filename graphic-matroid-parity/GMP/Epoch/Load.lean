import GMP.Epoch.Wake

/-! # A uniform bound for initialising both resident diagrams -/

namespace GMP.Epoch

open GMP.Queries.Digit GMP.Cost GMP.Near.Engine
open GMP.Near.Bins (Snapshot Changes)
open GMP.Near.Pure (Values)
open GMP.Near.Short (Menu)
open GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)

variable {E : Type} {c d k j : ℕ} {f b : Bool}
variable {a : Duo E} {S R : Snapshot E} {v : Values} {e : E}
  {x y : Batch 4} {U V : Menu × Menu}
  {z : a.Active} {w : a.Ready}

def zero : Menu × Menu := (Near.Pure.zero,Near.Pure.zero)

attribute [local irreducible] Near.Engine.start probe beginEpoch endEpoch

private theorem pair_cost {a b c d e f : ℕ} (p : a+b ≤ c) (q : d+e ≤ f) :
    a+d+1+(b+e) ≤ c+f+1 := by omega

theorem Duo.launch_spec {p q : Ports E}
    (lhs : a.l.Correct p true b c d) (rhs : a.r.Correct q false b c d)
    (lx : Fits x c d) (ry : Fits y c d) (tx : x.tiny = b) (ty : y.tiny = b)
    (ok : S.valid e) :
    let w := a.launch ((item x,item y),e)
    w.1.2 = e ∧ ∃ o : Stock a x y, o.Cold S zero w.1 ∧
      w.2 + o.saved w.1 ≤ beginFee a x y+1 := by
  obtain ⟨left,l,lr,lc,bill⟩ := lhs.launch lx tx ok
  obtain ⟨right,r,rr,rc,charge⟩ := rhs.launch ry ty ok
  have eq := both_eq (l := a.l.store) (r := a.r.store)
    (x := item x) (z := item y) (e := e) left right
  dsimp only [Duo.launch]
  rw [eq]
  exact ⟨rfl,⟨l,r,lr,rr⟩,⟨lc,rc⟩,pair_cost bill charge⟩

theorem Duo.expenses (a : Duo E) (x y : Batch 4) (i : ℕ) :
    beginFee a x y + i*(refresh a x y+2) =
      x.expense (a.l.amount x) i 0 + y.expense (a.r.amount y) i 0 := by
  simp only [Batch.expense,beginFee,refresh,Nat.mul_add,Nat.zero_mul,Nat.mul_one,Nat.mul_two]
  omega

end GMP.Epoch
