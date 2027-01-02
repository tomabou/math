import NR15.Tier.SrCanon

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Archive
open NR53 NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Phys.Reader.Collect.Balance Roll Finset Matrix
open NR53.Front NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR53.Branched NR53.Branched.Reduce NR53.Repair.Actual
open scoped Classical
variable {F : Type} [Field F] {n a k m e j q b p : ℕ}
  {z : Roll.Layer F} {i : Fin n} {h : Pile F} {s : ℤ}
  {x y : Slip F (Fin n)} {xs ys us vs : List (Slip F (Fin n))}
  {t u : Replace.Packet F} {ι : Type*} {f : ℤ → F}
open NR53.Branched.Refill
variable [DecidableEq F] {labels : Mem ℕ} {fees : Mem ℤ}

def empty (F : Type) [Field F] (n a : ℕ) : Front.Data F :=
  ((n,a),fun _ => 0,(fun _ _ => 0),fun _ => 0)

theorem Pinned.reader (u : Pinned i j h xs)
    (r : Fold.Read (orderTag n t) 0 xs)
    (lab : foot j h = labels i.val) (w : TrueDepth h) (v : Pile.Sums i.val h)
    (fees : Mem ℤ) (a : ℕ) :
    let y := emptyPage n a labels fees t
    (y.cell i.val xs.length).1 = j ∧
      (y.cell i.val xs.length).2.2 = canon (empty F n a) h := by
  let y := emptyPage n a labels fees t
  induction u with
  | @nil j h b =>
    rw [foot,ite_eq_left b] at lab
    exact ⟨lab.symm,(canon_flat _ w b).symm⟩
  | @out j h x xs m _ ih =>
    rw [Fold.Read,Nat.zero_add,has_note] at r
    have f : ¬ (y.flags xs.length).2.2.2.2 i.val := mt (r.1.2.area i).mp m
    have e : y.cell i.val (xs.length+1) = y.cell i.val xs.length := by
      change y.write i.val _ _ = _
      simp only [File.write,ite_eq_right f];rfl
    change (y.cell _ _).1 = j ∧ (y.cell _ _).2.2 = _
    rw [List.length_cons,e]
    exact ih r.2 lab w v
  | @hit j h x xs m b _ width val head _ ih =>
    rw [Fold.Read,Nat.zero_add,has_note] at r
    have f : (y.flags xs.length).2.2.2.2 i.val := (r.1.2.area i).mpr m
    have l : foot h.top.2.1 h.pop = labels i.val := (foot_pop b).trans lab
    obtain ⟨a₁,a₂⟩ := ih r.2 l (w.below.pop b) v.pop
    have pin : (y.flags xs.length).1 = x.center.val := r.1.2.pin
    have time : (y.flags xs.length).2.2.2.1 = x.width := r.1.2.time
    change (y.cell i.val xs.length).1 = h.top.2.1 at a₁
    change (y.cell i.val xs.length).2.2 = canon (empty F n a) h.pop at a₂
    have row : y.vectors xs.length i.val = x.values i := r.1.2.row i
    change (y.write i.val xs.length (y.cell i.val xs.length)).1 = j ∧
      (y.write i.val xs.length (y.cell i.val xs.length)).2.2 = _
    simp only [File.write,ite_eq_left f,a₁,a₂,pin,time,width,Int.toNat_natCast,row,
      Fin.val_inj,decide_eq_true_eq]
    exact ⟨head.symm,by rw [← delta,val];exact canon_push (empty F n a) v b⟩

end NR15.Small.Screen.Archive

