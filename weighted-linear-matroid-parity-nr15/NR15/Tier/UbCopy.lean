import NR15.Tier.UbBank
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Page
open NR53 Front Phys Finset NR15.Petal NR15.Small.Screen Vault Classical
variable {F : Type} [Field F] [DecidableEq F] {n a k i j h q : ℕ}
  {x : Vault.Library F} {z : Cabinet F} {ι : Type*} {T : ι → ℝ}
  {A : ι → Vault.Library F}
set_option maxHeartbeats 1000000


def cost (x : Library F) := (size x:ℝ)+1
theorem floor (x : Library F) : 1 ≤ cost x := by unfold cost; simp
theorem long (x : Library F) : (logFactor (rounds x):ℝ) ≤ cost x := by
  have b : logFactor (rounds x) < rounds x + 2 := Nat.log_lt_self _ (by omega)
  unfold cost size
  exact (Nat.cast_le.mpr (show logFactor (rounds x) ≤ _ from b.le.trans
    (Nat.add_le_add (Nat.le_add_left _ _) le_rfl))).trans (le_add_of_nonneg_right zero_le_one)

theorem copy_bank (A : ι → Library F) :
    Paid F A (fun i => bank (A i)) (fun i => cost (A i)) := by
  have b : Budget (fun i => cost (A i)) := fun _ => floor _
  have w := Fixed.var (F:=F) (X:=Library F)
  have h : Fixed F (fun u : Library F × ℕ => head u.1 u.2) := by wireStep
  have r := w.fst.fst.payTab ((Fixed.num 0).pair ((Fixed.num 0).pair (.num 0))) h A b
    (fun i => by change (extent (A i):ℝ) ≤ _;unfold cost size;push_cast
                 rw [← sub_nonneg];ring_nf;positivity)
  have d : Fixed F (fun _ : Library F => (atom F).val) := by
    simp only [atom,stamp,mark,label,Scope.Cell.val];wireStep
  have p : Fixed F (fun u : Library F × ℕ × ℕ => entry u.1 u.2.1 u.2.2) := by wireStep
  have z := Flat.copy (f:=entry) (u:=Vault.rounds) (v:=extent) A d w.fst.snd.snd w.fst.fst p b
    (fun i => by unfold cost size;push_cast;rw [← sub_nonneg];ring_nf;positivity)
  have a : Fixed F (fun u : Library F × ℕ × ℕ => shelf u.1 u.2.1 u.2.2) := by wireStep
  have y := Flat.copy (f:=shelf) (u:=Vault.rounds) (v:=fun x => 2*extent x) A (.num 0) w.fst.snd.snd
    ((Fixed.num 2).times w.fst.fst) a b
    (fun i => by unfold cost size;push_cast;rw [← sub_nonneg];ring_nf;positivity)
  exact (w.fst.paid A b).pair (r.pair (z.pair y))

theorem pay_pack (A : ι → Library F) :
    Paid F A (fun i => pack (A i)) (fun i => cost (A i)) := by
  have b : Budget (fun i => cost (A i)) := fun _ => floor _
  have s : Fixed F (fun x : Library F => (size x)) := by wireStep
  have v := Fixed.var (F:=F) (X:=Library F)
  have t := (v.fst.snd.snd.asInt.paid A b).seq
    (paid_log F (fun i => rounds (A i)) b (fun _ => long _))
  have r : Fixed F (fun _ : Library F => (fun _ : ℕ => 0 : Mem ℕ)) := by wireStep
  exact ((copy_bank A).pair (r.paid _ b)).pair
    (((Fixed.num 0).paid A b).pair ((s.paid A b).pair t))

end NR15.Chamber.Page
