import Rank2.OnlineLocal.Tasks
import Rank2.OnlineLocal.MergeSets
import Rank2.OnlineLocal.ShapeIndex

/-! The task queue and sparse saved paths constituting the
roster of an active pass. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Local.Round
variable {m d : ℕ}

structure Register (m : ℕ) where
  tasks : Bundle m
  held : Bag (Fin m)
  saved : Memo (Fin m) (Path m)

namespace Register

def empty (m : ℕ) : Register m := ⟨.empty _,.empty _,.empty ..⟩

def blank (_ : Fin m) : Path m := .start (.empty _)

noncomputable def spec (s : Register m) : Roster m :=
  ⟨s.tasks.spec,s.held.view,fun i => (s.saved.table blank i).spec⟩

@[simp] theorem empty_spec (m : ℕ) : (empty m).spec = Roster.empty m := by
  simp [empty,spec,Roster.empty,blank,Path.start_spec]

def keep (s : Register m) (i : Fin m) (p : Path m) : Run (Register m) :=
  chain (Online.join (s.held.put i true) (s.saved.put i p)) fun r => .step ⟨s.tasks,r.1,r.2⟩ 8

theorem keep_spec (s : Register m) (i : Fin m) (p : Path m) :
    (s.keep i p).val.spec = s.spec.keep i p.spec := by
  simp only [keep,chain,Online.join,Run.step,spec,Roster.keep,Bag.put_true,Memo.table_put]
  rw [map_update _ _ _ Path.spec]

theorem keep_cost (s : Register m) (i : Fin m) (p : Path m) :
    Charge (s.keep i p) (2*price m+40) := by
  have h : Charge (s.held.put i true) (price m) := s.held.put_cost i _
  have g : Charge (s.saved.put i p) (price m) := s.saved.put_cost i _
  rw [show 2*price m+40 = price m+price m+16+8+16 by omega]
  exact Charge.chain (b:=8) (h.join g) (Charge.step _ _)

def combine (s : Register m) (f : Bundle m) (U : Bag (Fin m)) (V : Bag (Line m))
    (H : Bag (Fin m)) : Register m :=
  let r := match f.requests with
    | [] => s.tasks.requests
    | w::_ => w::s.tasks.requests
  ⟨⟨U,V,r⟩,H,s.saved⟩

def fee (m : ℕ) := toll m+48
def allowance (m : ℕ) := (2*price m+52)+(2*toll m+52+(2*price m+52+1)+1)+1

def record (W : Wire) (s : Register m) (f : Bundle m) :
    EF' (book (W:=W) s.spec f.spec) spec (fee m) (allowance m) := by
  have h : Invoice.fee (Fin m) ≤ fee m := Nat.add_le_add_right (price_le_toll m) _
  have g : Invoice.fee (Line m) ≤ fee m := le_rfl
  let u := (Invoice.mergeAt W (by change 1 ≤ 3;decide) false s.tasks.used f.used).mono h le_rfl
  let v := (Invoice.mergeAt W (by change 3 ≤ 3;decide) false s.tasks.skip f.skip).mono g le_rfl
  let z := (Invoice.mergeAt W (by change 1 ≤ 3;decide) true s.held f.used).mono h le_rfl
  unfold book
  refine EF'.bind (out:=spec) (b:=2*toll m+52+(2*price m+52+1)+1) u (fun i => ?_)
  refine EF'.bind (out:=spec) (b:=2*price m+52+1) v (fun j => ?_)
  refine z.map (out:=spec) (s.combine f i j) ?_
  intro H
  cases he : f.requests with
  | nil => simp only [spec,Bundle.spec,combine,he,List.map_nil]
  | cons w l => simp only [spec,Bundle.spec,combine,he,List.map_cons]

end Register
end Rank2.OnlineLocal
