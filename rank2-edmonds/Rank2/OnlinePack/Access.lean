import Rank2.OnlinePack.Budget
import Rank2.OnlinePack.Read

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {α : Type} {u s v t p : ℕ} {l : List (Test α)}
variable {q : Access A α s}

structure Reads (q : Access A α s) (c t : ℕ) where
  center : ∀ i, EC (q.center i) c t
  core : ∀ i j, EC (q.core i j) c t
  base : ∀ i, EC (q.base i) c t
  left : ∀ i j, EC (q.left i j) c t
  right : ∀ i j, EC (q.right i j) c t

namespace Reads

@[macro_inline] def constant (e : Reads q c t) (hc : 8 ≤ c) (v : Atom α) :
    EC (q.constant v) c (t+8) := by
  cases v with
  | ref i => exact (e.base i).up (by omega)
  | _ => emit_ec

@[macro_inline] def pre (e : Reads q c t) (hc : 8 ≤ c) (v : Atom α) (i : Line s) :
    EC (q.pre v i) c (t+8) := by
  cases v with
  | ref j => exact (e.left j i).up (by omega)
  | _ => emit_ec

@[macro_inline] def post (e : Reads q c t) (hc : 8 ≤ c) (i : Line s) (v : Atom α) :
    EC (q.post i v) c (t+8) := by
  cases v with
  | ref j => exact (e.right i j).up (by omega)
  | _ => emit_ec

@[macro_inline] def assigned (e : Reads q c t) (v : Schedule l u) (hc : 64+t ≤ c) :
    EC (q.pack l u) c 64 := by
  have hl : Listing.fee (Merge.Block s 2) = 3 := rfl
  have hj : Listing.fee (Merge.Slot u 3) = 5 := rfl
  unfold Access.pack
  apply EC.up
  refine EC.pair (EC.pair (EC.tab e.center (by simp only [Auto.feeFin];omega))
    (EC.tab (fun i => EC.tab (e.core i) (by omega)) (by omega)))
    (EC.pair (EC.tab (a:=t+8) (fun j => ?_) (by omega))
      (EC.pair (EC.tab (fun j => EC.tab (a:=t+8) (fun i => ?_) (by omega)) (by omega))
        (EC.tab (fun i => EC.tab (a:=t+8) (fun j => ?_) (by omega)) (by omega))))
  · rw [← v.slot j];exact e.constant (by omega) _
  · dsimp only;rw [← v.slot j];exact e.pre (by omega) _ _
  · dsimp only;rw [← v.slot j];exact e.post (by omega) _ _
  · simp only [Auto.feeFin];omega

@[macro_inline] def pack (e : Reads q c t) (l : List (Test α)) (u : ℕ) (hc : 64+t ≤ c) :
    EC (q.pack l u) (c+1) 65 := by
  refine prepay (fun _ => create l u) rfl (create_cost l u) rfl ?_ (tally q l u)
  intro v hv
  exact e.assigned ⟨v,by subst v;exact creates l u⟩ hc

end Reads

end Rank2.OnlinePack

