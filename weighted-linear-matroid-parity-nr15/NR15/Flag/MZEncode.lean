import NR15.Flag.MZBucket
import NR53.WideLabPackTally
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate

open NR53 NR15.Run Finset NR53.Postorder NR53.Wedge.Spin.Deferred.Ledger
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*}
  {T : ι → ℝ} {k l i n m t o : ℕ}
local notation "pt" => NR53.Postorder.Split.cut

/-- The scalar row addresses and the compressed run data. -/
abbrev Seed (F : Type) := ((ℕ × Mem ℕ × Mem ℕ) × Replace.Packet F) × Split.Table × Mem ℕ
abbrev Bags := Mem Bag × Mem Bag × Mem Bag
abbrev Bundle (F : Type) := Seed F × Bags
abbrev Record (F : Type) := Mem Replace.Directive × Grid F

namespace Seed
variable (z : Seed F)
abbrev width := z.1.1.1
abbrev next := z.1.1.2.1
abbrev prev := z.1.1.2.2
abbrev tape := z.1.2
abbrev bands := z.2.1
abbrev addr := z.2.2
abbrev depth := z.tape.1
abbrev widths := z.bands.1*z.width
def board : Pack.Board :=
  (((z.tape.1,z.tape.2.1.2),fun _ => false,0,fun _ => 0),z.width)
def source (j : ℕ) := (j/z.width)*z.width + z.next (j%z.width)
def rewrite : Mem ℕ := tab 0 z.widths fun j => z.addr (z.source j)
def key (g : Grid ℕ) (j : ℕ) :=
  let t := j/z.width
  let f := g t (z.next (j%z.width))
  if pt z.bands t ≤ f ∧ f < pt z.bands (t+1) then f else z.depth
def position (j : ℕ) :=
  let t := j/z.width
  let f := z.addr (z.source j)
  if pt z.bands t ≤ f ∧ f < pt z.bands (t+1) then f else z.depth
def queue (g : Grid ℕ) : Bags :=
  (Bag.gather (z.key g) (fun j => j%z.width) z.widths,
   Bag.gather z.position (fun j => j%z.width) z.widths,
   Bag.gather (pt z.bands) id z.bands.1)
def bundle : Bundle F := (z,z.queue (z.board.grid z.bands))

end Seed

namespace Bundle
variable (z : Bundle F)
abbrev ticket := z.1
abbrev joins := z.2.1
abbrev edits := z.2.2.1
abbrev resets := z.2.2.2
def enter (r : Record F) (k : ℕ) : Mem Bool :=
  if (z.resets k).1 = 0 then (r.1 (k-1)).2.2.2.2 else fun _ => false
def flags (r : Record F) (k : ℕ) := (z.joins k).apply (z.enter r k) fun _ => true
def sparse (k : ℕ) := (z.edits k).apply (fun _ => (0:F))
  fun i => z.ticket.tape.2.2 k (z.ticket.next i)
def column (k : ℕ) : Mem F :=
  let i := (z.ticket.tape.2.1.2 k).1
  store (z.sparse k) (z.ticket.prev i) (z.ticket.tape.2.2 k i)
def write (k : ℕ) (r : Record F) (u : Mem Bool) (row : Mem F) : Record F :=
  let a := z.ticket.tape.2.1.2 k
  (store r.1 k (z.ticket.prev a.1,fun _ => 0,a.2.2.1,a.2.2.2.1,u),store r.2 k row)
def plain (F : Type) [Field F] : Record F :=
  (fun _ => (0,fun _ => 0,0,0,fun _ => false),fun _ _ => 0)
def record := scan (plain F) (fun k r => z.write k r (z.flags r k) (z.column k))
def cost (k : ℕ) : ℝ := ((z.joins k).1:ℝ) + (z.edits k).1 + 1
theorem positive (k : ℕ) : 1 ≤ z.cost k := by unfold cost; simp; positivity

theorem before (m k : ℕ) (b : k < m) :
    (z.record m).1 k = (z.record (k+1)).1 k ∧
    (z.record m).2 k = z.column k := by
  induction m,b using Nat.le_induction with
  | base =>
    exact ⟨rfl,store_same ..⟩
  | succ m b ih =>
    rw [record,scan,write]
    exact ⟨(store_other _ _ (show k ≠ m from Nat.ne_of_lt b)).trans ih.1,
      (store_other _ _ (show k ≠ m from Nat.ne_of_lt b)).trans ih.2⟩

theorem read (m k : ℕ) (b : k < m) :
    let a := z.ticket.tape.2.1.2 k
    (z.record m).1 k =
      (z.ticket.prev a.1,fun _ => 0,a.2.2.1,a.2.2.2.1,z.flags (z.record k) k) :=
  (z.before m k b).1.trans (store_same ..)

end Bundle

namespace Seed
variable (z : Seed F)
def transform : Replace.Packet F :=
  let u := z.bundle.record z.depth
  (z.depth,(z.width,u.1),u.2)

theorem total :
    ∑ k ∈ range z.depth, z.bundle.cost k ≤ 2*(z.widths:ℝ)+z.depth := by
  unfold Bundle.cost
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  have u : ∑ k ∈ range z.depth, ((z.bundle.joins k).1:ℝ) ≤ z.widths := by
    rw [←Nat.cast_sum]
    exact Nat.cast_le.mpr (Bag.amount _ _ _ _)
  have v : ∑ k ∈ range z.depth, ((z.bundle.edits k).1:ℝ) ≤ z.widths := by
    rw [←Nat.cast_sum]
    exact Nat.cast_le.mpr (Bag.amount _ _ _ _)
  linarith

end Seed
end NR15.Flag.Macro.Migrate
