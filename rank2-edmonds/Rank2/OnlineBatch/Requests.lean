import Rank2.OnlineBatch.Dispatch

/-! Scan each requested group and retain the first recorded failure.
The continuation is built only for the dictionary actually obtained. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace Rank2.Online.Batch
open Large Listing
variable {d m a s k c : ℕ} {B T J : Type} [Fintype B] [Address B] [Listing B]
    [DecidableEq B] [Fintype T] [Address T] [Listing T]
    [Address J] [DecidableEq J] {u : LevelKernels d m a s T}

namespace LevelEC

theorem requests_price (e : LevelEC u k) (p : Zones (Fin m)) (D : Finset (Fin m))
    (E : Finset (Line m)) (U : Finset J) (O : Type) [Fintype O] [Address O] [Listing O]
    (A : Finset (Line m)) (l : List D) (J₀ : B → Finset (Line m)) :
    Toll (Site.requests u p D E U O A l J₀) l.length := by
  induction l generalizing J₀ with
  | nil => exact Toll.ret _
  | cons i l ih =>
    rw [Site.requests,List.length_cons,Nat.add_comm]
    exact Toll.bind (Toll.weaken (e.dispatch_price _ _ _ _ _ _ _ _) (by omega))
      (fun _ => Toll.map (ih _) _)

@[macro_inline] def requests (e : LevelEC u k) (p : Districts (Fin m))
    (D : Finset (Fin m)) (E : Finset (Line m)) (U : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O]
    (A : Finset (Line m)) (l : List D) (J₀ : Labels B m)
    (hc : k+3*limit m+limit (Fintype.card B)+2*fee O+2*fee T+2*fee B+580 ≤ c :=
      by decide) :
    EF' (Site.requests u p.logical D E U O A l (Slots.view id J₀)) (status id) c 1 :=
  descendList (P:=fun l => ∀ J : Labels B m,
      EF' (Site.requests u p.logical D E U O A l (Slots.view id J)) (status id) c 1)
    (fun _ J => by
      rw [Site.requests]
      exact EF'.ret (view:=status id) (J,(none : Site.Failure m O)))
    (fun i l next J => by
      rw [Site.requests]
      let s := e.dispatch (c:=c-(limit m+fee B+fee O+305)) p D E U O A i J (by omega)
      refine EF'.mount (k:=2) s ?_ ?_ (by omega) (by omega)
      · rintro ⟨H,r⟩
        exact (next () H).map
          (fun y => (y.1,Site.combine (r.map (Prod.mk i.val)) y.2)) (fun _ => rfl)
      exact Toll.finish (Toll.weaken (e.dispatch_price _ _ _ _ _ _ _ _) (by omega))) l J₀

@[macro_inline] def requestSet (e : LevelEC u k) (p : Districts (Fin m))
    (D : Finset (Fin m)) (E : Finset (Line m)) (U : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O]
    (A : Finset (Line m)) (J₀ : Labels B m)
    (hc : k+3*limit m+limit (Fintype.card B)+2*fee O+2*fee T+2*fee B+581 ≤ c :=
      by decide) :
    EF' (Site.requests u p.logical D E U O A (ordered Finset.univ) (Slots.view id J₀))
      (status id) c 3 := by
  refine EF'.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EF'.enumerate (I:=D) ?_ ?_
  · intro l hl
    rw [← hl]
    exact e.requests p D E U O A l J₀ (by omega)
  rw [← Finset.card_univ,← length_ordered]
  exact e.requests_price _ _ _ _ _ _ _ _

end LevelEC
end Rank2.Online.Batch
