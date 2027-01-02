import NR15.Flag.BlockBatch

/-! The same procedure serves full, black-only and exceptional
circuits. Names of read-only physical coordinates may be sparse. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical
open NR53 NR15.Run NR15.Root DNS Finset RangeCheck
open NR15.Root.Flag Wires
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {ι : Type} {T : ι → ℝ}

namespace Packet
variable {e : I → ℕ} {U : Set I} {w : Sequence I F} {x : Packet F}
    {v : I → F} {f : I → F} {m : Mem F} {j : ℕ}

structure Valid (e : I → ℕ) (U : Set I) (w : Sequence I F)
    (v : I → F) (x : Packet F) : Prop where
  injective : Set.InjOn x.2.2.2 (Choice.keys x.1.2)
  same : x.1.1.2 = x.2.1.1.2
  row : ∀ i, x.2.1.2 (e i) = v i
  main : Computes e U (Choice.keys x.1.2 : Set ℕ) w x.1.1
  probe : Computes e Set.univ Set.univ w x.2.1.1

theorem Valid.at_index (c : Valid e U w v x)
    (read : ∀ i ∈ U, m (e i) = f i) (h : j < w.length)
    (g : j ∈ Choice.keys x.1.2) :
    Query.run (launch x) m (x.2.2.2 j) =
      f ⬝ᵥ w[j].1 - (v ⬝ᵥ w[j].1) * m x.2.2.1 := by
  refine (Query.read (x:=launch x) (m:=m) g c.injective).trans ?_
  change evaluate x.1.1.1 m (x.1.1.2 j) -
    evaluate x.2.1.1.1 x.2.1.2 (x.1.1.2 j) * m x.2.2.1 = _
  rw [c.main m f read j h g,c.same,c.probe _ v (fun i _ => c.row i) j h (Set.mem_univ _)]

def complete (y : Wires.Result F) (a : Mem F) (p : ℕ) (o : Mem ℕ) : Packet F :=
  ((Wires.complete y,Choice.all (Wires.len y)),(Wires.complete y,a),p,o)
def dark (y : Wires.Result F) (a : Mem F) (p : ℕ) (o : Mem ℕ) : Packet F :=
  ((Wires.restricted y,Choice.some (Wires.black y)),(Wires.complete y,a),p,o)

variable {χ : I → Bool} {prices : I → ℤ} {start : ℕ} {y : Wires.Result F}
    {a : Mem F} {p : ℕ} {o : Mem ℕ}
    (c : Wires.Correct e χ prices start w y)
    (row : ∀ i, a (e i) = v i)
    (inj : Set.InjOn o (range (len y)))

include c row inj in
theorem valid_complete : Valid e Set.univ w v (complete y a p o) := by
  refine ⟨?_,rfl,row,?_,c.full⟩
  · simpa [complete,Choice.all_keys] using inj
  intro m g r j h _
  exact c.full _ _ r j h (Set.mem_univ _)

include c in
theorem dark_keys : Choice.keys (dark y a p o).1.2 =
    (range (len y)).filter fun j => Wires.palette y j :=
  c.indices.1

include c row inj in
theorem valid_dark : Valid e {i | χ i = true} w v (dark y a p o) := by
  refine ⟨?_,rfl,row,?_,c.full⟩
  · rw [dark_keys c]
    exact inj.mono (filter_subset _ _)
  intro m g r j h u
  rw [Finset.mem_coe,dark_keys c] at u
  exact c.dark _ _ r j h (mem_filter.mp u).2

end Packet
end NR15.Flag.Numerical
