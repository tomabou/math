import Rank2.OnlineBatch.DyeEdge
import Rank2.OnlineBatch.DyeInsert
import Rank2.OnlineBatch.Residual
import Rank2.Large.Colour

/-! A visit charges its ownership query and sparse-set traversal against
the bitmap built by the probe. Carry the resulting set by reference. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

omit [Address E] [Listing E] [Numbered E] in
theorem mask_lower (r : List E) :
    AtLeast (PutMask.writeAll (W:=W) r) (Fintype.card E+r.length) := by
  induction r with
  | nil =>
    rw [PutMask.writeAll,List.length_nil,Nat.add_zero]
    exact AtLeast.tab _
  | cons x r ih =>
    intro K _ _ h y
    have t := ih h y
    simp only [PutMask.writeAll,Code.run,Run.bind,Run.step,List.length_cons]
    omega

omit [DecidableEq I] [Listing I] [Listing E] [Numbered E] in
theorem edges_lower (l : Reader E ℕ) (p : Prices n I) (D : Finset E)
    (o : OwnerMap n I E) (s : ℕ) (x : E) :
    Toll (Paint.edges l.view p.view D o.view (Cache.entry s) x) (Fintype.card E + D.card) := by
  rw [Paint.edges,PutMask.buildSet,← length_ordered D]
  exact Toll.weaken (Toll.runOn (Toll.scanAll _) (AtLeast.pair (AtLeast.none _)
    (mask_lower _))) (by omega)

@[noinline, nospecialize] def visit (l : Reader E ℕ) (p : Prices n I)
    (D : Finset E) (o : OwnerMap n I E) (s : ℕ) (x : E)
    (hc : charge n I E+fee I+5 ≤ c := by decide) :
    EF' (Paint.edges l.view p.view D o.view (Cache.entry s) x)
      (Prod.fst (β:={u : Finset E // u = insert x D})) c (fee I+fee E+18) := by
  refine EF'.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EF'.preparePaid (c:=c-1) (a:=fee I+fee E+15+1) (fun _ => addFresh x D)
    (addFresh_eq x D) (addFresh_work x D) rfl ?_
    (Toll.finish (Toll.weaken (edges_lower _ _ _ _ _ _) (by omega)))
  exact fun v hv => (edges l p D o s x (by omega)).attach (⟨v,hv⟩ : {u : Finset E // u=insert x D})

end Rank2.Online.Batch.Dye
