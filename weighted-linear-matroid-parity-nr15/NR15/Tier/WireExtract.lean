import NR15.Tier.WireCost
import NR15.Tier.WireVisible

/-! Exact costs of rectangular reads from the old directory and
of the one visible-copy scan per ordinary axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Reader
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
open NR53.Phys.Bands.Level.Print (search search_pos)
variable {F : Type} [Field F] [DecidableEq F]

def tall (f : File F) := count f.2.1 + f.1 + 1
def long (f : File F) := tall f + width f.2.1
def line (f : File F) : ℝ := (long f:ℝ) * search f.2.1
def time (f : File F) : ℝ := (tall f:ℝ) * line f

theorem tpos (f : File F) : 0 < tall f := Nat.succ_pos _
theorem lpos (f : File F) : 0 < long f := (tpos f).trans_le (Nat.le_add_right _ _)
theorem roomLine : Budget (line (F:=F)) :=
  (Budget.of_nat lpos).mul (fun _ => search_pos _)
theorem room : Budget (time (F:=F)) :=
  (Budget.of_nat tpos).mul roomLine

theorem name_cost (b : Bool) : Fixed F (fun z : File F × ℕ => name z.1 b z.2) := by circuit

variable {m n : File F → ℕ} {u v : File F → ℕ → Roll.Addr}

theorem pay_extract (r : Fixed F m) (c : Fixed F n) (a : Fixed F (fun z : File F × ℕ => u z.1 z.2))
    (b : Fixed F (fun z : File F × ℕ => v z.1 z.2))
    (low : ∀ f, m f ≤ tall f) (high : ∀ f, n f ≤ long f) :
    Paid F (@id (File F)) (fun f => extract f (u f) (v f) (m f) (n f)) time := by
  refine Paid.tabulate (n:=m) (f:=fun f i => tab 0 (n f)
    (fun j => Print.value f (u f i) (v f j))) room roomLine 1 ?_
    (r.paid id room) ((Fixed.lit 0).empty.paid id room) ?_
  · intro f
    rw [Nat.cast_one,one_mul,time]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (low _)) (roomLine.nonneg _)
  let w := fun k : Tick m => (k.1,k.2.val)
  let t := fun k : Tick m => n k.1
  have z := roomLine.pull (fun k : Tick m => k.1)
  have x := Fixed.var (F:=F) (X:=(File F × ℕ) × ℕ)
  refine Paid.tabulate (n:=t) (f:=fun k j => Print.value k.1 (u k.1 k.2.val) (v k.1 j))
    z (fun k => search_pos k.1.2.1) 1 ?_ ((Fixed.left.seq c).paid w z)
    ((Fixed.lit 0).paid w z) ?_
  · intro k
    rw [Nat.cast_one,one_mul,line]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (high _))
      (zero_le_one.trans (search_pos _))
  exact Print.paid_value x.fst.fst (x.fst.seq a) ((x.fst.fst.pair x.snd).seq b)
    (fun k : Tick t => (w k.1,k.2.val))

theorem pay_prepare : Paid F (@id (File F)) prepare time := by
  have x := Fixed.var (F:=F) (X:=File F)
  have i := fixed_count x.snd.fst
  have n := fixed_width x.snd.fst
  have c : Fixed F (fun z : File F × ℕ => Roll.ordinary z.2) := by circuit
  have l (f : File F) : f.1 ≤ tall f := by unfold tall;omega
  have t (f : File F) : f.1 ≤ long f := (l f).trans (Nat.le_add_right _ _)
  have g (f : File F) : width f.2.1 ≤ long f := Nat.le_add_left _ _
  have v := pay_extract (u:=fun f => name f true) (v:=fun _ => Roll.ordinary)
    x.fst n (name_cost true) c l g
  refine ((i.pair (x.fst.pair n)).paid id room).pair ?_
  refine (pay_extract (u:=fun f => name f true) (v:=fun f => name f false)
    x.fst x.fst (name_cost true) (name_cost false) l t).pair ?_
  apply Paid.pair
  · apply (((x.fst.pair n).paid id room).pair v).seq
    exact Fixed.payRect Fixed.left.fst Fixed.left.snd
      (show Fixed F (fun y : (((ℕ × ℕ) × Grid F) × ℕ) × ℕ => -y.1.1.2 y.1.2 y.2) by circuit)
      _ room (fun f => GridOp.grid (tpos f) (lpos f) (by
        unfold time line
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) (search_pos _)) (l _) (g _))
  refine (pay_extract (u:=fun f => name f false) (v:=fun _ => Roll.ordinary)
    x.fst n (name_cost false) c l g).pair ?_
  refine (pay_extract (u:=fun f => name f false) (v:=fun f => name f false)
    x.fst x.fst (name_cost false) (name_cost false) l t).pair ?_
  exact pay_extract (u:=fun _ => Roll.ordinary) (v:=fun _ => Roll.ordinary)
    i n c c (by intro f; unfold tall;omega) g

theorem fixed_candidate : Fixed F (fun z : (File F × ℕ) × ℕ => candidate z.1.1 z.1.2 z.2) := by
  have x := Fixed.var (F:=F) (X:=(File F × ℕ) × ℕ)
  have f := x.fst.fst
  have k := x.snd.dec (.num 1)
  have a : Fixed F (fun z : (File F × ℕ) × ℕ => Roll.ordinary z.1.2) := by circuit
  exact Fixed.by_test (x.snd.eq (.num 0)) (Print.cost_show f a (.num 0))
    (((Print.cost_pivot f k).eq x.fst.snd).both
      (Print.cost_show f ((f.pair k).seq (name_cost false)) (.num 0)))

theorem pay_pointers : Paid F (@id (File F)) pointers time := by
  let n := fun f : File F => width f.2.1
  have u := Budget.of_nat (tpos (F:=F))
  have r := u.pull (fun k : Tick n => k.1)
  have a := Fixed.var (F:=F) (X:=File F)
  refine Paid.tabulate (n:=n) (f:=pick) room u 1 ?_
    ((fixed_width a.snd.fst).paid id room) ((Fixed.num 0).paid id room) ?_
  · intro f
    rw [Nat.cast_one,one_mul,time,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Nat.cast_le.mpr (show n f ≤ long f from Nat.le_add_left _ _)).trans
      (le_mul_of_one_le_right (by positivity) (search_pos _))
  exact Fixed.argmax Fixed.left.fst fixed_candidate (.int 0)
    (fun k : Tick n => (k.1,k.2.val)) r
    (fun k => Nat.cast_le.mpr (show k.1.1 ≤ tall k.1 by unfold tall;omega))

end NR15.Tier.Wire.Reader
