import NR15.Loom.Recover

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

open Matrix Skew Skew.Hubs Wedge

structure Voucher (s : Cabinet F) : Prop where
  good : clean s.1.1.1.1
  scan : Scan.Sound (litData (armed s))

def price (s : Cabinet F) := fee s.1.1.1.1 + (s.1.1.1.1.1.1+1)*s.1.2.1

theorem Voucher.limit {s : Cabinet F} (p : Voucher s) {v : ℝ} (w : (price s:ℝ) ≤ v) :
    LimitAt s.1 v := by
  have t := p.scan
  refine ⟨⟨t.valid,fun i h => (t.names i h).1,?_⟩,?_,?_⟩
  · exact le_trans (Nat.cast_le.mpr (Nat.le_add_right _ _)) w
  · apply le_trans _ w
    unfold price
    exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_add_left ..))
  apply le_trans _ w
  rw [← Nat.cast_mul,mul_comm]
  exact Nat.cast_le.mpr ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_left ..))

theorem clean_of {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    (p : InputOK R x) (q : NoInside R D.B) : clean x := by
  intro i hi j hj u
  have w : i < n := hi.trans_le p.bound
  rw [p.length] at hj
  let a : Fin n := ⟨i,w⟩
  let b : Fin n := ⟨j,hj⟩
  have v : R.hub (R.ofAxis a) = R.hub (R.ofAxis b) :=
    Fin.ext ((p.hub a).symm.trans (u.trans (p.hub b)))
  have e : R.ofAxis a = R.ofAxis b := by simpa only [R.own] using congrArg R.ofAxis v
  have t : edge x i j = 0 := (p.mat a b).trans (q a b e)
  rwa [edge,ite_eq_left hi] at t

theorem voucher {U H : Type} [Fintype U] [Fintype H]
    {D : Family F (Fin n) U} {R : Hubs D H} {s : Cabinet F}
    {P : H → FamilyOut F (Fin n)} (p : Stacked R s P) : Voucher s :=
  ⟨clean_of p.root.data p.clean,Scan.sound p.root.lit⟩


end NR15.Loom
