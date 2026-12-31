import Rank2.OnlineLocal.JetRow
import Rank2.OnlineLocal.Survey
import Rank2.OnlineLocal.Must

/-! Executable marked areas for a query at coordinate i. The
old program already tests every element of the sparse area; that
test also pays for ordered enumeration. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Series
open Online Local Local.Sweep Large
variable {m : ℕ} {i : Fin m}

def marked (i : Fin m) : Run (Mark m i) :=
  let r := (Bag.empty _).put i true
  ⟨⟨r.val,by simp [r]⟩,r.work,r.peak⟩

theorem marked_spec (i : Fin m) : (marked i).val.spec = singletonAt i := by
  apply Subtype.ext
  simp [marked,Mark.spec,singletonAt]

theorem marked_cost (i : Fin m) : Charge (marked i) (price m) :=
  ⟨((Bag.empty _).put_cost i true).work,((Bag.empty _).put_cost i true).peak⟩

def extend (s : Mark m i) (j : Fin m) : Run (Mark m i) :=
  let r := s.set.put j true
  ⟨⟨r.val,by exact (show r.val.view = _ from s.set.put_true j).symm ▸
      (Finset.mem_insert_of_mem s.inside : i ∈ insert j s.set.view)⟩,r.work,r.peak⟩

theorem extend_spec (s : Mark m i) (j : Fin m) :
    (extend s j).val.spec = extendAt j s.spec := by
  apply Subtype.ext
  simp [extend,Mark.spec,extendAt]

theorem extend_cost (s : Mark m i) (j : Fin m) :
    Charge (extend s j) (price m) :=
  ⟨(s.set.put_cost j true).work,(s.set.put_cost j true).peak⟩

theorem site_floor (i : Fin m) (l : List (Fin m)) :
    Must (addSite (W:=Base m) i l) l.length := by
  induction l with
  | nil => exact Must.zero _
  | cons j l ih => rw [addSite];exact ih.test (ih.map (extendAt j))

def equal (i j : Fin m) : EC (Large.Tests.both (Code.le (A:=Base m) (.number i.val) (.number j.val))
    (.le (.number j.val) (.number i.val))) 64 0 := by emit_ec

def siteFee (m : ℕ) := 2*price m+64

def visit (i : Fin m) :
    (l : List (Fin m)) → EF' (addSite (W:=Base m) i l) Mark.spec (siteFee m) (price m+2)
  | [] =>
    let r := marked i
    let x := EF'.ret (A:=Base m) (view:=Mark.spec) (c:=siteFee m) r.val
    (EF'.charge r (marked_cost i) x).relabel
      (by rw [addSite,show r.val.spec = _ from marked_spec i]) |>.pad (by omega)
  | j::l => by
    rw [addSite]
    have h : 64 ≤ siteFee m := by unfold siteFee;omega
    exact (EF'.test ((equal i j).mono h le_rfl)
      (fun _ => visit i l)
      (fun _ => (visit i l).mapRun (out:=Mark.spec) (f:=extendAt j)
        (fun s => extend s j) (fun s => extend_cost s j) (fun s => extend_spec s j))
      (by unfold siteFee;omega)).pad (by omega)

def select (S : Bag (Fin m)) (i : Fin m) :
    EF' (addSite (W:=Base m) i (ordered S.view)) Mark.spec
      (siteFee m+(price m+16)) (price m+2+(price m+16)+1) := by
  let r := S.list
  have hs : Survey r r.val.length (price m+16) := by
    apply Survey.byCount S.list_cost
    have hl : r.val.length = S.count := by rw [show r.val = _ from S.list_val,length_ordered,S.card]
    rw [hl,Nat.mul_succ,Nat.add_mul]
    change price m * _+16 ≤ _
    omega
  exact (EF'.fund r hs (visit i r.val) (site_floor i r.val).pays).relabel
    (by rw [show r.val = _ from S.list_val])

end Rank2.OnlineLocal.Series
