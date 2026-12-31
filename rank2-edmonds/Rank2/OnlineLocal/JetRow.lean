import Rank2.OnlineLocal.JetIndex
import Rank2.OnlineLocal.Selector
import Rank2.Auto.Emit

/-! Initialize a row and perform one matrix-vector update on the
active sites. Both indices use the listing built from the sparse bag. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Series
open Online Local Local.Sweep
variable {m : ℕ}

def priceRow (m : ℕ) := toll m + price m + 256

def cell (S : Bag (Fin m)) (z : Selector m) (i : Dom S.view) :
    EC (if z.spec i.val then Code.atIdx (Code.seq .snd .snd : Code (Base m) _) i.val
      else .lit false) 64 (toll m+22) := by
  let r := z.get i.val
  let a := EC.branchI (t:=r.val=true)
    (p:=Code.atIdx (Code.seq .snd .snd : Code (Base m) _) i.val) (q:=.lit false)
    (c:=64) (a:=0) (b:=0)
    (fun _ => EC.atIdx (.seq .snd .snd) i.val) (fun _ => EC.lit false)
  exact (EC.charge r (z.get_cost i.val) a).relabel (by rw [show r.val = _ from z.get_val i.val])
    |>.pad (by omega)

def init (S : Bag (Fin m)) (z : Selector m) :
    EC (start S.view z.spec) (priceRow m) (price m+83) := by
  letI := listing S
  have h : Listing.fee (Dom S.view) = price m+80 := rfl
  let t := EC.tab (fun i => (cell S z i).mono (d:=priceRow m)
    (by unfold priceRow;omega) le_rfl) (by rw [h];unfold priceRow;omega)
  exact (EC.pair .arg t).pad (by rw [h];omega)

def entry (S : Bag (Fin m)) (i j : Dom S.view) :
    EC (term S.view i j) 128 0 := by emit_ec

def advance (S : Bag (Fin m)) :
    EC (move S.view) (priceRow m) (price m+83) := by
  letI := listing S
  have h : Listing.fee (Dom S.view) = price m+80 := rfl
  let v (i : Dom S.view) := EC.fixedSum (p:=term S.view i)
    (fun j => (entry S i j).mono (d:=priceRow m) (by unfold priceRow;omega) le_rfl)
    (by rw [h];unfold priceRow;omega)
  let t := EC.tab v (by rw [h];unfold priceRow;omega)
  exact (EC.pair .fst t).pad (by rw [h];omega)

structure Mark (m : ℕ) (i : Fin m) where
  set : Bag (Fin m)
  inside : i ∈ set.view

noncomputable def Mark.spec {i : Fin m} (s : Mark m i) : AreaAt i := ⟨s.set.view,s.inside⟩

def read {i : Fin m} (s : Mark m i) (j : Fin 2) :
    EC (readAt s.inside j) (priceRow m) 0 :=
  EC.atIdx .snd (endpoint s.set ⟨i,s.inside⟩ j) (by unfold priceRow;omega)

end Rank2.OnlineLocal.Series
