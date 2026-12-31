import Rank2.OnlineBristle.Collection

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Forest.Space UniformForest UniformForest.Queue Internal Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t : ℕ} {Y : Memory m p} {q : Meso.Delay.Handler m n p a}
    {R : Vector (Thin.Choice (Line m)) m} {r : Bristle.Index Y}
open scoped Classical

variable {S : Finset Y.nodes} {u : Code A (OnlineShelf.Cells Y (indices Y R) S)}

@[macro_inline] def rowAt (v : Layout Y) (j : Ref Y) (i : Line m)
    (hi : Y.forest.set j.idx i.1 = true) : Line (count (Y.forest.set j.idx)) :=
  Eq.mp (congrArg Line (v.fits j).card)
    ((⟨((v.road j).number i.1).getD 0,by
      rw [(v.fits j).number hi,(v.fits j).card]
      exact (Component.locate (Component.points_cover _) i.1 hi).isLt⟩,i.2) :
      Line (v.road j).size)

theorem rowAt_eq (v : Layout Y) (j : Ref Y) (i : Line m)
    (hi : Y.forest.set j.idx i.1 = true) :
    rowAt v j i hi = OnlineShelf.row Y j.idx i hi := by
  have hd : ∀ n s : ℕ, ∀ h : n = s, ∀ i : Line n,
      (Eq.mp (congrArg Line h) i).1.val = i.1.val ∧
      (Eq.mp (congrArg Line h) i).2 = i.2 := by
    rintro _ _ rfl i
    exact ⟨rfl,rfl⟩
  unfold rowAt
  refine Prod.ext (Fin.ext ((hd _ _ (v.fits j).card _).1.trans ?_)) (hd _ _ (v.fits j).card _).2
  exact congrArg (fun x : Option ℕ => x.getD 0) ((v.fits j).number hi)

theorem countAt (R : Vector (Thin.Choice (Line m)) m) (j : Ref Y) :
    (viewAt R j).1 = (indices Y R j.idx).1 := congrArg Sigma.fst (viewAt_eq R j)

@[macro_inline] def entry (R : Vector (Thin.Choice (Line m)) m) (j : Ref Y)
    (l : Fin (indices Y R j.idx).1) : Line m :=
  (viewAt R j).2 ⟨l.val,by rw [countAt];exact l.isLt⟩

theorem entry_eq (R : Vector (Thin.Choice (Line m)) m) (j : Ref Y)
    (l : Fin (indices Y R j.idx).1) : entry R j l = (indices Y R j.idx).2 l := by
  have h : ∀ e f : Thin.Choice (Line m), ∀ ht : e=f, ∀ l : Fin f.1,
      e.2 (Fin.cast (congrArg Sigma.fst ht).symm l) = f.2 l := by
    rintro e _ rfl l
    rfl
  exact h _ _ (viewAt_eq R j) l

@[macro_inline] def offset (R : Vector (Thin.Choice (Line m)) m) (j : Ref Y)
    (l : Fin (indices Y R j.idx).1) (i : Line m) : Line (indices Y R j.idx).1 :=
  (l,if i = entry R j l then 0 else 1)

theorem offset_eq (R : Vector (Thin.Choice (Line m)) m) (j : Ref Y)
    (l : Fin (indices Y R j.idx).1) (i : Line m) :
    offset R j l i = OnlineShelf.col Y (indices Y R) j.idx l i := by
  rw [offset,entry_eq]
  rfl

structure Zone (m p : ℕ) where
  state : Memory m p
  pivot : Bristle.Index state
  active : Finset state.nodes

@[noinline,nospecialize] def takeJob (g : Guard (Zone m p)) (s : Shape m)
    (j : Ref g.spec.state) (hj : j.idx ∈ g.spec.active) :
    EC (OnlineShelf.pick g.spec.pivot g.spec.active j.idx hj) c (2*limit m+1) :=
  takeEC s j hj

@[macro_inline] def selectEC (s : Shape m) (j : Ref Y) (hj : j.idx ∈ S) :
    EC (OnlineShelf.pick r S j.idx hj) c (2*limit m+1) :=
  Guard.call (P:=fun g : Zone m p => Shape m → ∀ (j : Ref g.state) (hj : j.idx ∈ g.active),
    EC (OnlineShelf.pick g.pivot g.active j.idx hj) c (2*limit m+1))
    takeJob ⟨Y,r,S⟩ s j hj

@[noinline,nospecialize] def twoCells (i : I) (j : J)
    (t : Run (Store I (Store J K))) : Run K :=
  (t.bind fun a => (Run.step i 32).bind fun r => Online.tick (a.read r)).bind
    fun b => (Run.step j 32).bind fun s => Online.tick (b.read s)

@[macro_inline] def pairRead [Fintype I] [Fintype J] {p : Code A (Mat I J)}
    (e : EC p c b) (i : I) (j : J) (hc : b+1 ≤ c) :
    EC (Code.get p i j) c 0 where
  run h x := twoCells i j (e.run h x)
  ok := ((e.atIdx i hc).atIdx j (by omega)).ok
  same := ((e.atIdx i hc).atIdx j (by omega)).same

@[macro_inline] def readEC (v : Layout Y) (R : Vector (Thin.Choice (Line m)) m)
    {u : Code A (OnlineShelf.Cells Y (indices Y R) S)} (a : EC u c 1)
    (s : Shape m) (j : Ref Y) (hj : j.idx ∈ S) (l : Fin (indices Y R j.idx).1)
    (hc : 2*limit m+8 ≤ c) (i z : Line m) :
    EC (OnlineShelf.panel (indices Y R) S u j.idx hj l i z) c 0 := by
  if he : v.area j i.1 then
    have hi := (v.contains j i.1).symm.trans he
    rw [OnlineShelf.panel,dite_eq_left hi,← rowAt_eq v j i hi,← offset_eq R j l z]
    let g := a.seq (selectEC s j hj)
    exact pairRead g (rowAt v j i hi) (offset R j l z) (by omega)
  else
    have hi : ¬ Y.forest.set j.idx i.1 = true := by rwa [← v.contains]
    rw [OnlineShelf.panel,dite_eq_right hi]
    exact EC.lit false (by omega)

end Rank2.OnlineBristle

