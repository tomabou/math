import NR15.Jetty.Gap

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jetty

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
open NR15.Root.High NR15.Root.High.Logbook NR15.Cedar NR15.Vote NR15.Radius
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m k l o j t a r : ℕ}
  {f g : Replace.Packet F} {i x : Fin n} {e : Fin m ↪ Fin n}
  {R : ℕ → ℕ → Prop} {color : Fin n → Bool} {μ : Fin n → Prop}
  {G : Matrix (Fin n) (Fin n) F}
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
set_option maxHeartbeats 700000
open Branched.Refill
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {H H' : Form F (Fin n → F)} {y z : File F} {vs vs' : Fast.Ranges}
  {bit : ℕ → Bool}
local notation "u₀" => Old.replay τ y H
local notation "u₁" => Old.replay τ z H'
local notation "C" => Logbook.count


variable [NeZero n]

theorem held (h : RunsTo u₀ color y.count)
    (q : Gap y.tape color μ r k j o i)
    (v : Sparse.Listed n a y vs)
    (s : Uniform color y.tape vs.1 bit) :
    Held u₀ u₀ (checkpoints vs.1) μ (r:ℤ) k := by
  have b : o < y.count := q.good
  obtain ⟨l,u,c,d⟩ := v.good.partition.inside (q.next.trans b)
  let t := cut vs.1 (l+1)
  have e : t ≤ o := by
    by_contra! f
    obtain ⟨x,x₀,x₁,x₂⟩ := q.dark
    exact x₂ ((s.flat l u j o ⟨c,d⟩ ⟨c.trans q.next.le,f⟩ x x₁).mpr x₀)
  refine ⟨i,q.first,t,⟨l+1,u,rfl⟩,?_,?_⟩
  · intro x m
    exact q.clean x ((h o b).closed i x (join_after h e b.le m) q.last)
  have z := q.long
  have a₀ := gain h i (show k+1 ≤ t from (q.order.trans d)) (e.trans b.le)
  rw [Logbook.succ q.first] at a₀
  have a₁ : C y.tape i j < C y.tape i t := Logbook.inc q.mid d
  omega


end NR15.Jetty
