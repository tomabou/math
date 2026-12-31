import Rank2.OnlineLocal.JetPeak
import Rank2.OnlineLocal.Append
import Rank2.Internal.HitOrder

/-! Score one candidate and then compare it to the running
minimum. The source always executes a test even when the area's
initial bag was empty. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Series
open Online Local Local.Sweep Large
variable {m : ℕ} {i : Fin m}

theorem one_paid (S : Bag (Fin m)) (z : Selector m) (N : ℕ) (i : Fin m) (j : Fin 2) :
    Must (single S.view z.spec N i j) 1 := by
  unfold single
  cases ordered S.view with
  | nil =>
    let s := (marked i).val
    have he : s.spec = singletonAt i := marked_spec i
    change Must (computeAt z.spec N j (singletonAt i)) 1
    rw [←he]
    exact (first_paid s j N 0).pre _
  | cons k l =>
    rw [addSite]
    apply Must.bind
    exact Must.start _ _

theorem see_paid (S U : Bag (Fin m)) (z t : Selector m) (N : ℕ) (i : Fin m) :
    Must (see S.view U.view z.spec t.spec N i) 1 := by
  unfold see twin
  exact (((one_paid S z N i 0).leftSide _).bind _).around _ _

def seeExtra (m : ℕ) := 2*singleExtra m+34

def seeAt (S U : Bag (Fin m)) (z t : Selector m) (N : ℕ) (i : Fin m) :
    EF (see S.view U.view z.spec t.spec N i) (singleFee m) (seeExtra m) :=
  (bothAt S U z t N (i,0)).around (g:=fun _ => .fst) .snd (fun _ => EC.fst)
    |>.pad (by unfold seeExtra;omega)

def optionAt (W : Wire) (d : Choice m) (p : Option (Choice m)) :
    EF (prefer (W:=W) d p) 64 1 := by
  cases p with
  | none => exact EF.ret d
  | some e =>
    exact (EF'.test (view:=id)
      (EC.le (.plus (.number e.p) (.number e.q)) (.plus (.number d.p) (.number d.q)))
      (fun _ => EF.ret e) (fun _ => EF.ret d)).pad

def suggest (i : Fin m) (x : Peak × Peak) : Option (Choice m) :=
  match x with
  | (some (p,a),some (q,_)) => some ⟨(i,a),p,q⟩
  | _ => none

theorem suggest_eq (i : Fin m) (x : Peak × Peak) : suggest i x = propose i x := by
  rcases x with ⟨_|⟨p,a⟩,_|⟨q,b⟩⟩ <;> rfl

def scanFee (m : ℕ) := singleFee m + seeExtra m + 64

def scanAt (S U : Bag (Fin m)) (z t : Selector m) (N : ℕ) :
    (l : List (Fin m)) → (d : Choice m) →
      EF (scan S.view U.view z.spec t.spec N l d) (scanFee m) 1
  | [],d => EF.ret d
  | i::l,d => by
    rw [scan]
    refine EF'.offset (seeAt S U z t N i) (out:=id) (r:=3) (fun x => ?_)
      (see_paid S U z t N i).pays (by unfold scanFee;omega) (by unfold scanFee;omega)
    let v := (optionAt (Board m) d (suggest i x)).mono (d:=scanFee m)
      (by unfold scanFee;omega) le_rfl
    rw [←suggest_eq]
    exact v.bind (out:=id) (f:=scan S.view U.view z.spec t.spec N l)
      (scanAt S U z t N l)

end Rank2.OnlineLocal.Series
