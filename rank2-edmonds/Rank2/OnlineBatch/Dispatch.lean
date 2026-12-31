import Rank2.OnlineBatch.MeasureGroup
import Rank2.OnlineBatch.DispatchPrice

/-! One requested local block. Fetch the group from its dictionary,
measure its size once, and pass that size to the bounded tester. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace Rank2.Online.Batch
open Large Listing
variable {d m a s k c : ℕ} {B T J : Type} [Fintype B] [Address B] [Listing B]
    [DecidableEq B] [Fintype T] [Address T] [Listing T]
    [Address J] [DecidableEq J] {u : LevelKernels d m a s T}

namespace LevelEC
@[macro_inline] def dispatchAt (e : LevelEC u k) (p : Districts (Fin m))
    (D : Finset (Fin m)) (E : Finset (Line m)) (U : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O]
    (A : Finset (Line m)) (i : D) (J₀ : Labels B m)
    (G : Finset (Fin m)) (hg : G=p.logical.group i.val) (z : ℕ) (hz : z=G.card)
    (hc : k+2*limit m+limit (Fintype.card B)+fee O+2*fee T+fee B+272 ≤ c := by decide) :
    EF' (Site.dispatch u p.logical D E U O A i (Slots.view id J₀)) (status id)
      c (fee B+fee O+300) := by
  let f := e.process (c:=c) i.val G z hz O (U ⊕ E) J₀
    (by change _+3*3+fee O+2*fee T+fee B+260 ≤ _;omega)
  let t := localCode (d:=d) (O:=O) (E:=E) (U:=U) (c:=c) G A (by omega)
  rw [Site.dispatch,← hg]
  let b := 1+((3+(fee O+62)+1)+3+1)+1
  refine EF'.mono (a:=b+1+(fee B+216)+1+1+(5+1)+1) ?_ le_rfl (by unfold b;omega)
  exact f.fixed
    (EC.fst.pair (((EC.snd.seq EC.fst).seq t).pair (EC.snd.seq EC.snd)))
    (EC.snd.pair (EC.fst.seq EC.snd))

@[macro_inline] def dispatch (e : LevelEC u k) (p : Districts (Fin m))
    (D : Finset (Fin m)) (E : Finset (Line m)) (U : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O]
    (A : Finset (Line m)) (i : D) (J₀ : Labels B m)
    (hc : k+2*limit m+limit (Fintype.card B)+fee O+2*fee T+fee B+273 ≤ c := by decide) :
    EF' (Site.dispatch u p.logical D E U O A i (Slots.view id J₀)) (status id)
      c (limit m+fee B+fee O+303) := by
  let t := p.group
  refine EF'.mono (c:=c-1+1)
    (a:=limit (Fintype.card (Fin m))+(fee B+fee O+300+1+1)+1) ?_
    (by omega) (by rw [Fintype.card_fin];omega)
  refine EF'.fetch (i:=p.logical.group i.val) (b:=limit (Fintype.card (Fin m)))
    (fun _ => t.read i.val) rfl (t.work _) (t.peak _) ?_
  intro G hg
  refine EF'.prepareEq (i:=G.card) (d:=1) (n:=G.card) (fun _ => sized G none)
    (by rw [sized_eq];rfl) (sized_work G none le_rfl le_rfl) (by rw [sized_eq];rfl)
    (fun z hz => e.dispatchAt (c:=c-1) p D E U O A i J₀ G hg z hz (by omega)) ?_
  exact Toll.weaken (e.dispatch_price _ _ _ _ _ _ _ _) (by rw [hg];omega)

end LevelEC
end Rank2.Online.Batch
