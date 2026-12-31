import Rank2.OnlineLocal.Append
import Rank2.OnlineLocal.Classify
import Rank2.OnlineLocal.Records
import Rank2.Union.Realize

/-! Determine a representative in each nonzero class by a lazy
ordered scan. The output contains one sparse root map and one sparse
membership set. The logical coordinate order is unchanged. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Anchor
open Online Local Large Keys.Locate
variable {m d : ℕ}

def empty (m : ℕ) : Routing m := ⟨.empty _ _,.empty _⟩

@[simp] theorem empty_spec (m : ℕ) : (empty m).spec = Keys.Locate.empty m := by
  simp [empty,Routing.spec,Keys.Locate.empty]

def attach (s : Routing m) (i j : Line m) : Run (Routing m) :=
  chain (s.root.put i j) fun r => chain (s.live.put i true) fun l => .step ⟨r,l⟩ 8

theorem attach_val (s : Routing m) (i j : Line m) :
    (attach s i j).val.spec = Keys.Locate.attach s.spec i j := by
  simp [attach,chain,Run.step,Routing.spec,Keys.Locate.attach]

theorem attach_cost (s : Routing m) (i j : Line m) :
    Charge (attach s i j) (2*toll m+40) := by
  unfold attach
  rw [show 2*toll m+40 = toll m+(toll m+8+16)+16 by omega]
  exact Charge.chain (s.root.put_cost _ _) (Charge.chain (s.live.put_cost _ _) (Charge.step _ _))

def initial (m : ℕ) : EC (Keys.Locate.begin (number m)) 128 6 := by emit_ec
def store (i j : Line m) : EC (write (number m) i j) 128 2 := by emit_ec
def normalize (m : ℕ) : EC (finish (number m)) 128 4 := by emit_ec

def matchesAt (i j : Line m) :
    EC (Keys.matchesLabel (number m i) (number m j)) 128 0 := by emit_ec

def locate (i : Line m) : EF (Keys.locate (number m) i) 128 0 :=
  EF'.test ((EC.atIdx .fst (number m i)).isZero)
    (fun _ => EF.ret none)
    (fun _ => OnlineLocal.seek (fun j => matchesAt i j) (by decide))

def record (s : Routing m) (i : Line m) :
    (j : Option (Line m)) →
      EF' (Keys.Locate.record (number m) s.spec i j) Routing.spec 128 (2*toll m+44)
  | none => (EF'.ret s).pad (by omega)
  | some j =>
    let e := (EF'.exec (view:=Routing.spec) (store i j) (attach s i j).val)
    ((EF'.charge _ (attach_cost s i j) e).pad (b:=2*toll m+44) (by omega)).relabel (by rw [attach_val];rfl)

def fee (m : ℕ) := 2*toll m+256

theorem touch (i : Line m) :
    Must (Keys.locate (number m) i) 1 := Must.start _ _

def walkAll (m : ℕ) :
    EF' (walk (number m) (Keys.locate (number m)) (ordered Finset.univ))
      Routing.spec (fee m) 1 := by
  let z := (Numbered.code (I:=Line m)).symm
  refine (spanLoop z
    (P:=fun l => EF' (walk (number m) (Keys.locate (number m)) l) Routing.spec (fee m) 1)
    (fun _ => (EF'.ret (view:=Routing.spec) (empty m)).relabel (by rw [empty_spec];rfl))
    (fun i l ih => ?_) _ le_rfl).relabel (by rw [suffix_all,InOrder.listed])
  rw [walk]
  refine (ih ()).append (d:=128) (b:=11+(2*toll m+44)+1) (fun s => ?_)
    (fun s => (((touch i).leftSide _).bind _).pays) (by unfold fee;omega)
  exact ((locate i).leftSide _).bind (record s i)

def locateAll (m : ℕ) :
    EF' (Keys.locateAll (number m)) Routing.spec (fee m) 15 := by
  have h : 128 ≤ fee m := by unfold fee;omega
  exact ((walkAll m).beforeBy ((initial m).mono h le_rfl )).afterBy (f:=fun _ => Keys.Locate.finish (number m))
    (fun _ => (normalize m).mono h le_rfl)

def coerce (d m : ℕ) :
    EC (Keys.coerce (number m) (Line m) d) 2261 4 := by emit_ec

def realize (e : Tagger d (2*m)) :
    EF' (Keys.realize (number m) (Line m) e.labels.spec) Routing.spec
      (2261+fee m) 38 :=
  let r := ((coerce d m).seq e.square).mono (d:=2261+fee m) (Nat.le_add_right ..) le_rfl
  (EF.exec r ()).bind (f:=fun _ => Keys.locateAll (number m)) (out:=Routing.spec) (fun _ => (locateAll m).mono (Nat.le_add_left ..) le_rfl)

end Rank2.OnlineLocal.Anchor
