import NR15.Sparse.Tariff

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shuttle

open NR53 Matrix Finset Module NR53.Wedge NR53.Skew Spin Spin.Deferred
open NR53.Branched Spin.Deferred.Ledger Wedge.Recover
open Spin.Deferred.Circuit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {m n r k j o i h : ℕ} {T U : I → ℝ} {a : I → X}
  {V : Type} [Fintype V] [DecidableEq V] {g : V} {B : Base V n} {D : V → Act F n}
  {e : Fin m ↪ Fin n} {H : Form F (Fin m → F)} {σ : Fin m → Bool}
  {l : List V} {d : Desk F} {b : Flip.Board F} {x : Flank F}

structure Head (d : Desk F) (n r j : ℕ) : Prop where
  out : d.screen.charge ≤ rate n r j
  stamp : d.bill true d.screen.outBoard ≤ 2*rate n r j
  print : printCost (firstBoard d) ≤ rate n r j
  last : d.bill false (middleBoard d) ≤ 2*rate n r j
  width : (atop d).1 = span n
  height : (flank d (atop d)).list.1 ≤ r
  valid : ∀ i < (flank d (atop d)).list.1, (flank d (atop d)).list.2 i < span n
  sweep : let x := flank d (atop d)
          second (x,first x) = x.ready.post

theorem estimate (h : i ≤ r) (n j : ℕ) : stageBudget n i ≤ rate n r j := by
  apply le_trans _ (funds ..)
  unfold stageBudget
  gcongr

theorem Panel.head (u : Panel d n r j) : Head d n r j := by
  obtain ⟨V,_,B,D,k,σ,H,z,p,_⟩ := u
  obtain ⟨l,t⟩ := listing V
  obtain ⟨o,w⟩ := z.bounds t
  have h : tally (stageColor d.screen B D) ≤ r := by omega
  have c := z.screened t
  have q := launched d c
  have y : (flank d (atop d)).list.1 = tally (stageColor d.screen B D) :=
    row_number c.size c.color
  have a := (stageBudget.lower n r).trans (funds n r j)
  refine ⟨?_,?_,?_,?_,c.size,y.trans_le h,fun i v => (q.rows.valid i v).1,
    pair_sweeps q z t⟩
  · rw [z.table.charge_eq]
    exact estimate (by omega : tally σ ≤ r) n j
  · rw [z.bill_eq true z.table.initial,two_mul]
    exact add_le_add a (estimate h _ _)
  · rw [print_cost (z.first t)]
    exact estimate h n j
  · rw [z.bill_eq false (z.middle t),two_mul]
    exact add_le_add a (estimate (by omega : tally (inputColor d.screen B D) ≤ r) _ _)


end NR15.Shuttle
