import Rank2.OnlineLocal.Records
import Rank2.Contact.Trail

/-! A trail records a sparse area and a reason at each entrance.
A reason holds a handle to the preceding persistent area. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Local.Round
variable {m : ℕ}

structure Reason (m : ℕ) where
  before : Bag (Fin m)
  axis : Fin 2
  side : Fin 2

structure Path (m : ℕ) where
  area : Bag (Fin m)
  why : Memo (Fin m) (Reason m)

def Reason.empty (m : ℕ) : Reason m := ⟨Bag.empty _,0,0⟩

noncomputable def Reason.spec (r : Reason m) : Cause m := ⟨r.before.view,r.axis,r.side⟩

namespace Path

def start (S : Bag (Fin m)) : Path m := ⟨S,Memo.empty ..⟩

def reason (p : Path m) (i : Fin m) : Run (Reason m) :=
  chain (p.why.read i) fun r => .step (r.getD (Reason.empty m)) 4

noncomputable def spec (p : Path m) : Trail m := ⟨p.area.view,fun i => (p.reason i).val.spec⟩

theorem start_spec (S : Bag (Fin m)) :
    (start S).spec = ⟨S.view,fun _ => ⟨∅,0,0⟩⟩ := by
  simp [spec,start,reason,Reason.spec,Reason.empty,chain,Run.step,Memo.read,Memo.empty]

theorem reason_cost (p : Path m) (i : Fin m) : Charge (p.reason i) (price m+20) :=
  Charge.chain (p.why.read_cost i) (Charge.step _ _)

def add (p : Path m) (a : Fin 2) (e : Line m) : Run (Path m) :=
  chain (join (p.area.put e.1 true) (p.why.put e.1 ⟨p.area,a,e.2⟩)) fun u =>
    .step ⟨u.1,u.2⟩ 8

theorem add_spec (p : Path m) (a : Fin 2) (e : Line m) :
    (p.add a e).val.spec = p.spec.add a e := by
  unfold spec Trail.add
  simp only [add,chain,join,Run.step,Bag.put_true]
  congr 1
  funext i
  change (((p.why.put _ _).val.view i).getD (Reason.empty m)).spec = _
  rw [Memo.view_put]
  by_cases he : i=e.1
  · subst i;rw [Function.update_self,Function.update_self];rfl
  rw [Function.update_of_ne he,Function.update_of_ne he]
  rfl

theorem add_cost (p : Path m) (a : Fin 2) (e : Line m) :
    Charge (p.add a e) (2*price m+40) := by
  rw [show 2*price m+40=price m+price m+16+8+16 by omega]
  have hp : Charge (p.area.put e.1 true) (price m) := p.area.put_cost _ _
  have hw : Charge (p.why.put e.1 ⟨p.area,a,e.2⟩) (price m) := p.why.put_cost _ _
  exact Charge.chain (b:=8) (hp.join hw) (Charge.step _ _)

end Path

end Rank2.OnlineLocal
