import Rank2.OnlineBatch.Issue

/-! One batch pays for the label scan and at least one operation
even when the underlying range is empty. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace Rank2.Online.Batch
open Large Listing
variable {d m n w H G a s k : ℕ}
    {I J B T : Type} [Fintype I] [Address I] [Fintype J] [Address J] [DecidableEq J]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    [Fintype T] [Address T] [Listing T] {u : LevelKernels d m a s T}
    {q : Scheme n w H G}

omit [DecidableEq J] in
theorem SchemeEC.build_price (f : SchemeEC q) (α : Site m I J)
    (p : Zones (Fin m)) (D E : Finset (Line m)) (U : Finset J) (O : Type) :
    AtLeast (Site.build (d:=d) (O:=O) q α p D E U) 1 := by
  rw [Site.build,Site.make]
  refine AtLeast.pair (m:=0) (n:=1) (AtLeast.none _) ?_
  refine AtLeast.pair (m:=0) (n:=1) (AtLeast.none _) ?_
  refine AtLeast.seq (m:=0) (n:=1) (AtLeast.none _) ?_
  refine AtLeast.pair (m:=0) (n:=1) (AtLeast.none _) ?_
  refine AtLeast.pair (m:=1) (n:=0) ?_ (AtLeast.none _)
  simp only [Scheme.rightBlock,Scheme.minus,Scheme.times,Code.call]
  refine AtLeast.seq (m:=1) (n:=0) ?_ (AtLeast.none _)
  refine AtLeast.pair (m:=0) (n:=1) (AtLeast.none _) ?_
  exact AtLeast.weaken (AtLeast.seq (AtLeast.none _) f.paid) (by omega)

namespace LevelEC

theorem issue_price [Listing I] [Listing J] (e : LevelEC u k) (f : SchemeEC q)
    (α : Site m I J) (p : Districts (Fin m)) (D : Finset (Fin m))
    (F : Finset (Line m)) (U : Finset J) (O : Type) [Fintype O] [Address O] [Listing O]
    (J₀ : B → Finset (Line m)) :
    Toll (Site.issue q u α p.logical D F U O J₀) (m+1) := by
  rw [Site.issue]
  let r := e.arrange (c:=3*limit m+201) α p F O le_rfl
  rw [← Nat.zero_add (m+1)]
  refine @Toll.bind _ _ _ _ _ 0 (m+1) _ _ (Toll.right r.passes _) ?_
  intro E
  refine @Toll.bind _ _ _ _ _ m 1 _ _ (Toll.weaken (upload_price _ _) (Nat.le_add_right ..)) ?_
  intro A
  rw [Site.submit]
  refine @Toll.after _ _ _ _ 0 1 _ _ ?_ (fun _ => AtLeast.none _)
  refine @Toll.pre _ _ _ _ 1 0 _ _ (Toll.weaken (e.requests_price _ _ _ _ _ _ _ _)
    (Nat.zero_le _)) ?_
  refine AtLeast.pair (m:=0) (n:=1) (AtLeast.none _) ?_
  refine AtLeast.pair (m:=1) (n:=0) ?_ (AtLeast.none _)
  exact AtLeast.seq (AtLeast.none _) (f.build_price _ _ _ _ _ _)

end LevelEC
end Rank2.Online.Batch
