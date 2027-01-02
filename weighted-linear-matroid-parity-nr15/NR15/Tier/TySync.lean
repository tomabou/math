import NR15.Tier.SrPacking
import NR15.Tier.TpStable
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius.March
open NR53 Front Phys Phys.Uncut Classical Matrix NR53.Repair NR53.Repair.Actual
open NR15.Chamber NR15.TwinTree NR15.Small.Screen NR15.Small.Screen.Dual
open NR15.Small.Screen.Archive
variable {F : Type} [Field F] [DecidableEq F] {n a k : ℕ}
  {z : Cabinet F} {v : Small.Screen.Dual.View F} {lib : Vault.Library F}
  {c : Canvas F} {hdr : Header}
set_option maxHeartbeats 900000


structure Sync (n a : ℕ) (lib : Vault.Library F) (c : Canvas F) : Prop where
  data : Vault.Good n a lib c.cache
  tight : Tight n (c.load (fun _ => 0) 0 0)

theorem Sync.read (u : Sync n a lib c) (e : (c.start hdr).1.1.1 = thin z) :
    Vault.Good n a lib z.2 ∧ Tight n z := by
  let p := (c.start hdr).1.1.1
  have t : Tight n p := u.tight
  have d : Vault.Good n a lib p.2 := u.data
  unfold p at d t
  rw [e] at d t
  exact ⟨d.same (fun _ _ => ⟨rfl,rfl,fun _ _ => rfl⟩),
    t.link (fun _ => ⟨rfl,fun _ _ => ⟨rfl,rfl,rfl⟩⟩) (fun _ => rfl) rfl rfl⟩

theorem cap_same (n a : ℕ) (z : Cabinet F) (i : ℕ) (e : i < n) :
    SameScalars (z.2 i) (Small.Screen.cap n a z i) := by
  rw [Small.Screen.cap,tab_in _ _ e]
  refine ⟨rfl,rfl,fun j m => ?_⟩
  simp only [item,canon,tab_in _ _ m]
  rfl

theorem SameScalars.twin {u v : Pile F} (e : SameScalars u v) :
    TwinTree.Same u v := by
  refine ⟨e.ht,fun i m => ?_⟩
  have g := e.val i m
  exact ⟨congrArg (fun t : Cell F => t.1) g,congrArg (fun t : Cell F => t.2.1) g,congrArg (fun t : Cell F => t.2.2.1) g⟩

theorem Sync.resume (g : Vault.Good n a lib z.2)
    (t : Tight n z) (w : cols z = n) (r : Small.Screen.rows z = a)
    (p : v.1.1.1 = thin z) (e : v.2.2 = Small.Screen.cap (cols z) (Small.Screen.rows z) z) :
    Sync n a lib (Dual.resume v) := by
  rw [w,r] at e
  constructor
  · change Vault.Good n a lib v.2.2
    rw [e]
    exact g.same (cap_same n a z)
  apply t.link
  · intro i
    change TwinTree.Same (z.2 i.val) (v.2.2 i.val)
    rw [e];exact SameScalars.twin (cap_same n a z _ i.isLt)
  · intro i
    change (z.2 i.val).1 = (v.2.2 i.val).1
    rw [e];exact (cap_same n a z _ i.isLt).len
  · funext i
    have c : cols (thin z) = n := w
    simp only [currentPin,Dual.resume,Canvas.load,Canvas.heads,p,heads,c,tab_in _ _ i.isLt]
    rfl
  funext i
  change z.1.1.1.2 i.val = tab 0 (cols v.1.1.1) _ i.val
  rw [tab_in _ _ (i.isLt.trans_eq (by rw [p];exact w.symm))]
  rw [p];rfl

end NR15.Radius.March
