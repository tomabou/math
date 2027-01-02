import NR15.Tier.PaperPay
import NR15.Tier.FeedPay
/-! The list and grid construction budget in a single component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR15.Tier.Stream Sparse SignedTerminal
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} (x : Hand F)

def rack (x : Hand F) := 17*(rows x+1)
def yard (x : Hand F) := Panel.rate (rack x) (rack x) (2*pairs x)
theorem rack_pos : 0 < rack x := by unfold rack;omega
theorem rack_bound : 4*rows x+3 ≤ rack x := by unfold rack;omega

theorem room {r k : ℕ} (h : r ≤ rack x) (v : k ≤ 2*pairs x+rack x) :
    (r:ℝ) ≤ yard x ∧ (k:ℝ) ≤ yard x ∧ (r:ℝ)*k ≤ yard x := by
  have u := rack_pos x
  exact Wire.GridOp.grid (m:=rack x+rack x) (t:=2*pairs x+rack x)
    (by omega) (by omega) (by rw [Nat.cast_add,Nat.cast_add];exact Panel.area u) (h.trans (Nat.le_add_right ..)) v

theorem yard_ok : 1 ≤ yard x :=
  (Nat.one_le_cast.mpr (rack_pos x)).trans
    (room x le_rfl (Nat.le_add_left (rack x) (2*pairs x))).1

theorem covered (h : ℕ) (p : h ≤ 2*pairs x+rack x) : (h:ℝ) ≤ yard x :=
  (room x le_rfl p).2.1

theorem yard_line : (↑(2*pairs x:ℕ):ℝ) ≤ yard x := covered x _ (Nat.le_add_right ..)

theorem yard_sum : (↑(2*pairs x:ℕ):ℝ)*rack x ≤ yard x := by
  rw [mul_comm]
  exact (room x le_rfl (Nat.le_add_right ..)).2.2

variable {x}
structure ValidList (x : Hand F) (y : Output) : Prop where
  length : y.1 = 2*pairs x
  sparse : ∀ i : Fin y.1, (y.2 i.val).1 ≤ 2*rows x+2

theorem Cell.Result.validList {d : Cell F} {y : Output} {s : Saved F} (p : d.Result y s) :
    ValidList d.x y := ⟨p.length,p.sparse⟩

section
variable (x : I → Hand F) (y : I → Output) (e : ∀ i, ValidList (x i) (y i))
include e

theorem paid_records :
    Paid F (fun i => (x i,y i)) (fun i => (ledger (x i) (y i),records (x i) (y i)))
      (fun i => yard (x i)) := by
  let n := fun i => (y i).1
  let T := fun i => yard (x i)
  let U := fun i => (rack (x i):ℝ)
  let X := fun j : Tick n => x j.1
  let L := fun j : Tick n => (y j.1).2 j.2.val
  have v : Budget T := fun i => yard_ok _
  have u : Budget U := Budget.of_nat (fun i => rack_pos _)
  have q (i) : (n i:ℝ)*U i ≤ ↑(1:ℕ)*T i := by
    rw [Nat.cast_one,one_mul]
    dsimp only [n]
    rw [(e i).length]
    exact yard_sum (x i)
  have w : Budget (fun j : Tick n => U j.1) := fun j => u _
  have b (j : Tick n) : (↑(rows (X j)+(L j).1:ℕ):ℝ) ≤ U j.1 := by
    apply Nat.cast_le.mpr
    have a : (L j).1 ≤ 2*rows (X j)+2 := (e j.1).sparse j.2
    exact le_trans (by omega) (rack_bound (X j))
  have f : Fixed F (fun z : (Hand F × Output) × ℕ => (z.1.1,z.1.2.2 z.2)) := by circuit
  have g := f.paid (fun j : Tick n => ((x j.1,y j.1),j.2.val)) w
  apply Paid.pair
  · apply Paid.tabulate (n:=n) (f:=fun i k => receipt (x i) ((y i).2 k)) v u 1 q
      Paid.input.snd.fst (((Fixed.num 0).pair (Fixed.num 0).empty).pair (Fixed.int 0) |>.paid _ v)
    exact g.seq (paid_receipt X L w b)
  apply Paid.tabulate (n:=n) (f:=fun i k => page (rows (x i)) (pairs (x i)) ((y i).2 k))
    v u 1 q Paid.input.snd.fst (((Fixed.num 0).pair (Fixed.num 0).empty).paid _ v)
  exact g.seq (paid_page X L w b)
end

end NR15.Tier.Deal
