import Rank2.OnlineLocal.SeatVisit
import Rank2.OnlineLocal.FuseRun
import Rank2.Internal.HitMask

/-! A Boolean mask is represented by one default bit and a sparse
dictionary of exceptions. Scan only the occupied list for a small
restriction, or scan the global list once for a full mask. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Large
variable {m q n : ℕ} {W : Wire} {I : Type}

structure Selector (m : ℕ) where
  base : Bool
  entries : Memo (Line m) Bool

namespace Selector
open Local.Lens.Mask

noncomputable def spec (s : Selector m) := s.entries.table fun _ => s.base

def uniform (m : ℕ) (b : Bool) : Selector m := ⟨b,Memo.empty _ _⟩

@[simp] theorem uniform_val (m : ℕ) (b : Bool) : (uniform m b).spec = fun _ => b := by
  simp [uniform,spec]

def get (s : Selector m) (i : Line m) : Run Bool :=
  chain (s.entries.read i) fun b => .step (b.getD s.base) 4

@[simp] theorem get_val (s : Selector m) (i : Line m) :
    (s.get i).val = s.spec i := rfl

theorem get_cost (s : Selector m) (i : Line m) : Charge (s.get i) (toll m+20) :=
  Charge.chain (s.entries.read_cost _) (Charge.step _ _)

def add (s : Selector m) (i : Line m) : Run (Selector m) :=
  chain (s.entries.put i true) fun t => .step ⟨s.base,t⟩ 4

theorem add_val (s : Selector m) (i : Line m) :
    (s.add i).val.spec = Function.update s.spec i true := by simp [spec,add,chain,Run.step]

theorem add_cost (s : Selector m) (i : Line m) : Charge (s.add i) (toll m+20) :=
  Charge.chain (s.entries.put_cost _ _) (Charge.step _ _)

def fee (m n : ℕ) := 2*toll m+n+256

theorem paid (W : Wire) (R : Route m) (e : Line m) (l : List (Line m)) :
    EF'.Pays (Lens.Mask.select (W:=W) R e l) l.length := by
  suffices Online.Must (Lens.Mask.select (W:=W) R e l) l.length from this.pays
  induction l with
  | nil => exact Online.Must.zero _
  | cons i l ih => exact (ih.map (fun f => Function.update f i true)).test ih

def same (W : Wire) (x y : Line m) : EC (Fuse.equal (W:=W) x y) 128 0 := by emit_ec

def walk (W : Wire) (R : Routing m) (e : Line m) (f : I → Run (Line m))
    (hf : ∀ i, Charge (f i) n) :
    (l : List I) → EF' (Lens.Mask.select (W:=W) R.spec e (l.map fun i => (f i).val))
      spec (fee m n) 1
  | [] => (EF'.ret (uniform m false)).relabel (by simp [Lens.Mask.select])
  | i::l =>
    let u := (f i).val
    let a := (same W (R.get u).val e).mono (d:=fee m n) (by unfold fee;omega) le_rfl
    let r := EC.charge (f i) (hf i) (EC.charge _ (R.get_cost u)
      (a.relabel (q:=Fuse.equal (R.spec.root u) e) (by rw [R.get_val])))
    (EF'.test r
      (fun _ => (walk W R e f hf l).mapRun (out:=spec)
        (f:=fun x => Function.update x u true) (fun t => t.add u)
        (fun t => t.add_cost _) (fun t => t.add_val u))
      (fun _ => walk W R e f hf l) (by unfold fee;omega)).pad

def all (W : Wire) (R : Routing m) (e : Line m) :
    EF' (full (W:=W) R.spec e) spec (fee m 4+3) 5 := by
  let l := Listing.make (I:=Line m) ()
  have h : Survey l (Fintype.card (Line m)) 3 := Survey.listing (Line m)
  let a := walk W R e (fun i : Line m => Run.step i 4) (fun i => Charge.step i 4) l.val
  let b := a.relabel (q:=Lens.Mask.select (W:=W) R.spec e l.val) (by simp [Run.step])
  have hp := paid W R.spec e l.val
  rw [Listing.length] at hp
  let r := EF'.fund l h b hp
  exact r.relabel (by rw [Listing.order];rfl)

def someAt (W : Wire) (s : Seats m q) (R : Routing m) (e : Line m) (l : List (Assign.Pos s)) :
    EF' (Lens.Mask.select (W:=W) R.spec e (l.map (Layout.Seat.source s.spec)))
      spec (fee m (price q+36)) 1 := by
  let a := walk W R e (Assign.origin s) (Assign.origin_cost s) l
  exact a.relabel (by simp only [Assign.origin_val])

def narrowFee (m q : ℕ) := fee m (price q+36) + Assign.fee m q + 4

def limitedAt (W : Wire) (s : Seats m q) (R : Routing m) (e : Line m) :
    EF' (limited (W:=W) s.spec R.spec e) spec (narrowFee m q) 7 :=
  let x := (Assign.visitList W s).mono (d:=narrowFee m q) (by unfold narrowFee;omega) le_rfl
  x.bind (out:=spec) (b:=1)
    (f:=fun l : List (Assign.Pos s) => Lens.Mask.select (W:=W) R.spec e (l.map (Layout.Seat.source s.spec)))
    fun l => (someAt W s R e l).mono (by unfold narrowFee;omega) le_rfl

end Selector
end Rank2.OnlineLocal
