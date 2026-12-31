import NR53.ReduceCorrect
import NR53.CollectPaid

/-! A local fusion law for the entire physical output, including cells left unused by compression. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical
variable {x y : Item F}
variable {v : Item F}

theorem pack_add (n : ℕ) (t : Replace.Packet F) (x : Item F) :
    pack n (Phys.Reader.Collect.addLine t x) = update n x (pack n t) := by
  let u := Phys.Reader.Collect.addLine t x
  have e (k) (h : k ≤ t.1) : scanTo n u k = scanTo n t k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change update n (fetch u k) (scanTo n u k) = update n (fetch t k) (scanTo n t k)
      rw [ih (by omega),show fetch u k = fetch t k by
        simp [u,fetch,Phys.Reader.Collect.addLine,store,show k ≠ t.1 by omega]]
  change update n (fetch u t.1) (scanTo n u t.1) = _
  rw [e _ le_rfl,show fetch u t.1 = x by simp [u,fetch,Phys.Reader.Collect.addLine]]
  rfl

theorem update_put (h : test n x y = true) (k : ℕ) :
    update n x (put n t k y) = put n t k (overlay n x y) := by
  have r : fetch (put n t k y) k = y := by simp [fetch,put]
  simp only [update,show (put n t k y).1 = k+1 from rfl,Nat.add_sub_cancel,r,
    Nat.zero_lt_succ,decide_true,h,ite_true]
  have s {Y : Type} (g : Mem Y) (a b : Y) : store (store g k a) k b = store g k b := by
    funext j;by_cases w : j = k <;> simp [store,w]
  simp only [put,s]

theorem overlay_assoc (h : test n y v = true) :
    overlay n x (overlay n y v) = overlay n (overlay n x y) v := by
  have e : y.1.1 = v.1.1 := by
    by_contra d
    simp [test,d] at h
  simp only [overlay,add_assoc]
  congr 1
  funext i
  by_cases l : i < n
  · simp only [tab_in _ _ l,e]
    let d : F := if decide (v.1.1 = i) then 1 else 0
    change v.2 i + y.2 i - d + x.2 i - d = v.2 i + (y.2 i + x.2 i - d) - d
    abel
  rw [tab_out _ _ (le_of_not_gt l),tab_out _ _ (le_of_not_gt l)]

theorem fuse (p : x.1.1 = y.1.1) (r : x.1.2.2.2.2 = y.1.2.2.2.2) (t : Replace.Packet F) :
    update n x (update n y t) = update n (overlay n x y) t := by
  have g : test n x y = true := by
    simp [test,p,r,masks_ok]
  let v := fetch t (t.1-1)
  have u : test n (overlay n x y) v = test n y v := rfl
  have d : test n x (overlay n y v) = test n y v := by simp [test,p,r,overlay]
  conv =>
    lhs;arg 3;rw [update]
  conv => rhs;rw [update]
  rw [u]
  split
  · split
    next a => rw [update_put (d.trans a),overlay_assoc a]
    exact update_put g _
  exact update_put g _

end NR53.Branched.Reduce
