import NR15.Tide.Shift
import NR15.Tide.Restore
import NR15.Tide.Limits
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tide

open NR53 NR53.Front NR15.Rake NR15.Loom Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem Bool} {K : ι → Mem Bool}
  {v : ℝ} {s : Cabinet F}


def price (s : Cabinet F) (f : Mem Bool) :=
  Islet.price s.1.1.1.1 f + (s.1.1.1.1.1.1+1)*s.1.2.1

theorem Safe.costs (p : Safe s.1.1.1.1 f) (u : (price s f:ℝ) ≤ v) : Costs s.1 f v := by
  refine ⟨⟨p.shape,(Nat.cast_le.mpr (Nat.le_add_right _ _)).trans u⟩,?_,?_⟩
  · exact le_trans (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_add_left ..))) u
  refine le_trans ?_ u
  rw [← Nat.cast_mul,mul_comm]
  exact Nat.cast_le.mpr ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_left ..))

theorem climb (s : ι → Cabinet F) (y : ∀ i, Valid (s i) (K i))
    (z : ∀ i, Costs (s i).1 (K i) (T i)) :
    Paid F (fun i => (s i,K i)) (fun i => Front.climb (s i)) T := by
  have b := Paid.input (a:=fun i => (s i,K i)) (F:=F) (T:=T)
  have t := ((b.fst.seq (Tide.pay_arm s z)).pair b.snd).seq
    (Tide.pay_travel (fun i => armed (s i))
      (fun i => ⟨⟨(z i).bound.width,(z i).bound.labels,(z i).bound.keep⟩,(z i).bound.due⟩)
      (fun i => (y i).safe.sparse) (fun i => (y i).closed) (fun i => (y i).silent))
  exact ((b.fst.pair t).pair b.snd).seq (Tide.pay_shift (x:=s)
    (z:=fun i => (travel (armed (s i))).1) (d:=fun i => (travel (armed (s i))).2)
    z (fun i => (y i).silent))

theorem pay_hop (s : ι → Cabinet F) (y : ∀ i, Valid (s i) (K i))
    (e : ∀ i, Safe (hopBack (s i)).1.1.1.1 (K i))
    (u : ∀ i, (price (s i) (K i):ℝ) ≤ T i)
    (w : ∀ i, (price (hopBack (s i)) (K i):ℝ) ≤ T i) :
    Paid F (fun i => (s i,K i)) (fun i => hopBack (s i)) T := by
  have t := Tide.climb s y (fun i => Safe.costs (s:=s i) (y i).safe (u i))
  exact (t.pair Paid.input.snd).seq (Tide.pay_restore (fun i => Front.climb (s i))
    (fun i => Safe.costs (s:=hopBack (s i)) (e i) (w i)) (fun i => (e i).sparse))


end NR15.Tide
