import Rank2.OnlineBatch.Prefix

/-! A nonempty pass pays for at least the ambient dimension,
independently of the number of assigned input coordinates. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m n w H D d a s k c r l : ℕ} {I J O T B : Type}
    [Fintype I] [Address I] [Listing I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype O] [Address O] [Listing O]
    [Fintype T] [Address T] [Listing T]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    {b : Batches m B r} {u : Scheme n w H D} {v : LevelKernels d m a s T}

theorem LevelEC.front_price (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (p : Districts (Fin m))
    (F : B → Finset (Line m)) (Y : B → Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O]
    (J₀ : B → Finset (Line m)) (l : ℕ) (hb : 0 < Fintype.card B) :
    Toll (Site.front l (Site.runAll u v α b p.logical F Y O J₀)) (m+1) := by
  rw [Site.front,Site.runAll]
  have hl : 0 < (ordered (Finset.univ : Finset B)).length := by simpa using hb
  generalize ordered (Finset.univ : Finset B) = L at *
  cases L with
  | nil => simp at hl
  | cons i L =>
    rw [Site.runList]
    refine @Toll.weaken _ _ _ (0+(m+1+L.length)+0) (m+1) _ ?_ (by omega)
    refine Toll.withData ?_ (AtLeast.none _) (fun _ => AtLeast.none _)
    refine Toll.bind ?_ (fun _ => Toll.map (e.runList_price f _ _ _ _ _ _ _) _)
    exact Toll.weaken (Toll.withData (e.issue_price f _ _ _ _ _ _ _)
      (AtLeast.none _) (fun _ => AtLeast.none _)) (by omega)

variable [Numbered B]

@[macro_inline] def LevelEC.front (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (h : BlocksEC b) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (Y : Reader B (Finset J))
    (O : Type) [Fintype O] [Address O] [Listing O]
    (J₀ : Labels B m) (l : ℕ)
    (hc : k+3*limit m+3*limit (Fintype.card B)+2*fee O+2*fee T+3*fee B+1120 ≤ c :=
      by decide) :
    EF' (Site.front l (Site.runAll u v α b p.logical F.view Y.view O (Slots.view id J₀)))
      (status id) c (fee B+25) := by
  rw [Site.front]
  refine EF'.mono (a:=5+1+(fee B+2)+1+1+(13+1)+1) ?_ le_rfl (by omega)
  exact (e.runAll f α h p F Y O J₀ hc).fixed ((EC.fst.seq EC.fst).pair EC.snd)
    (((EC.snd.seq EC.fst).pair (EC.fst.seq (EC.fst.seq EC.snd))).pair (EC.snd.seq EC.snd))

def notes (x : Book B m l × Answer m) := (pages x.1,x.2)

@[macro_inline] def through {α : Site m I J} {x : α.Passage d s B T O l}
    (e : EF' x notes c 5) :
    EF' (Site.through x) notes c 54 :=
  e.fixed (b:=27) (d:=17) (by emit_ec) (by emit_ec)

end Rank2.Online.Batch
