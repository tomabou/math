import Rank2.OnlineLocal.StockChange
import Rank2.OnlineLocal.Gather
import Rank2.Auto.Emit

/-! Scalar part of the shelf. Saved centers are indexed by the base
address. Vacancies in a reused layout are explicitly cleared. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Stock
open Online Local Local.History Local.History.Shelf
variable {m k N c : ℕ}

def atSlot (N i : ℕ) : Fin (N+1) :=
  if h : i ≤ N then ⟨i,Nat.lt_succ_of_le h⟩ else 0

def start (W : Wire) (k N : ℕ) : EC (Shelf.start W k N) 128 16 := by
  change EC (.keep (.pair (.tab fun _ => .lit false) (.matrix fun _ _ => .lit false) :
    Code W (Forest.Station.Center (width k) 2)) (.tab fun _ => .snd)) 128 16
  emit_ec

/-- Keeping the source address behind a guard prevents construction of
a second, unmetered ordinal table in closures for the inner loop. -/
noncomputable def fromSlot {d : ℕ} (s : Seats m (width k))
    (r : Code (Input d m k N) (Values k)) : Code (Input d m k N) (Values k) :=
  .pair (.tab fun j => if s.spec.slot j = none then .lit false else .atIdx (.seq r .fst) j)
    (.seq r .snd)

@[noinline,nospecialize] def copySlot (s : Seats m (width k)) (d N : ℕ)
    (hc : price (width k)+64 ≤ c) (g : Guard (Code (Input d m k N) (Values k)))
    (r : EC g.spec c 0) : EC (fromSlot s g.spec) c 5 := by
  unfold fromSlot
  refine EC.pair (EC.tab (I:=Fin (width k)) (a:=1+(price (width k)+20)+1)
    (fun j => ?_) ?_) (r.seq .snd)
  · rw [←s.get_val]
    refine EC.charge _ (s.get_cost j) ?_
    exact EC.branchI (fun _ => EC.lit false (by omega))
      (fun _ => (r.seq .fst).atIdx j (by omega))
  · rw [show Listing.fee (Fin (width k)) = 1 from rfl]
    omega

def copy (s : Seats m (width k)) (i d N : ℕ) (hc : price (width k)+64 ≤ c) :
    EC (Shelf.copy (k:=k) s.spec i d N) c 5 :=
  Guard.call (P:=fun g : Code (Input d m k N) (Values k) =>
    EC g c 0 → EC (fromSlot s g) c 5) (copySlot s d N hc)
    (.atIdx .snd (atSlot N i)) (EC.atIdx .snd _ (by omega))

def saveCode (i : Option ℕ) (d m k N : ℕ) :
    EC (Shelf.saveCode i d m k N) 128 8 := by
  let r : EC (.seq .fst .snd : Code (Tmp d m k N) (Cache k N)) 128 3 := .seq .fst .snd
  cases i with
  | none => exact (r.pair (.seq .snd .snd)).pad (by decide)
  | some j =>
    exact ((r.write (.addr (atSlot N j)) (.seq .snd .fst)).pair (.seq .snd .snd)).pad (by decide)

def fetch (s : Stock m k N) (t : Slip m) (v : Seats m (width k)) (d : ℕ)
    (hc : 2*price (width k)+256 ≤ c) :
    EC (Shelf.fetch s.spec t.spec v.spec d N) c (3*price (N+1)+192) := by
  let a := (s.old t).val
  let i := (s.home t).val
  let r := copy (k:=k) a.table i d N (c:=c) (by omega)
  let b : EC (.seq .fst (.seq .snd .fst) :
      Code (Input d m k N) (Mat (Line m) (Line m))) c 5 := .seq .fst (.seq .snd .fst)
  let e : EC (.seq .fst (.seq .snd .snd) :
      Code (Input d m k N) (Mat (Line m) (Fin 2))) c 5 := .seq .fst (.seq .snd .snd)
  let y := (EC.seq .fst .fst).pair ((Assign.gatherCore v b (by omega)).pair
    ((Assign.gatherRight v e (by rw [show Listing.fee (Fin 2) = 1 from rfl];omega)).pair r))
  exact (EC.charge _ (s.old_cost t) (EC.charge _ (s.home_cost t) y)).pad (by omega)

end Rank2.OnlineLocal.Stock
