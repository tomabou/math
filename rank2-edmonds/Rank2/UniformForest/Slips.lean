import Rank2.UniformForest.Locate
import Rank2.UniformForest.ByTag

set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

namespace Ports

variable {z₂ : Bank A (Line m) (Line m)}

variable {routes : Routes Y}


variable (t : Positions Y) (x y : Ref Y)
    (hy : y.idx ∈ counts t x.idx)

@[macro_inline] def attach (x y : Ref Y) (i : Line m)
    (hi : Y.forest.set x.idx i.1 = true) (z : Notice Y) (he : z.ref.idx=y.idx) :
    Slip Y x.idx y.idx :=
  ⟨i,hi,he ▸ z.memo⟩

theorem attached (u : Archive.Position Y x.idx y.idx) (z : Notice Y)
    (he : z.ref.idx=y.idx) :
    attach x y (coord u.1) u.1.1.property z he =
      Archive.attach x.idx y.idx u z.view he := by
  rfl


theorem attached_eq (u u' : Line m) (h : u=u')
    (hu : Y.forest.set x.idx u.1) (z : Notice Y) (he : z.ref.idx=y.idx) :
    attach x y u hu z he = attach x y u' (by rw [←h];exact hu) z he := by
  cases h
  rfl

@[macro_inline] def record (t : Positions Y) (x y : Ref Y)
    (hy : y.idx ∈ counts t x.idx) (v : Chart s c b) (hc : 2*b+528 ≤ c) :
    FF (Archive.atRoute s (positions t) x.idx y.idx) c 21 := by
  classical
  have hp : positions t x.idx y.idx = some (Archive.read (positions t) x.idx ⟨y.idx,hy⟩) := (Option.some_get _).symm
  rw [Archive.atRoute,hp]
  change FF (Archive.slip s x.idx y.idx (Archive.read (positions t) x.idx ⟨y.idx,hy⟩)) _ _
  unfold Archive.slip
  rw [←v.layout.pivot_eq]
  have hl : (coord (Archive.read (positions t) x.idx ⟨y.idx,hy⟩).1, coord (Archive.read (positions t) x.idx ⟨y.idx,hy⟩).2) = locate t x y hy := (located t x y hy).symm
  have ha : coord (Archive.read (positions t) x.idx ⟨y.idx,hy⟩).1 = (locate t x y hy).1 := congrArg Prod.fst hl
  have hb : coord (Archive.read (positions t) x.idx ⟨y.idx,hy⟩).2 = (locate t x y hy).2 := congrArg Prod.snd hl
  rw [ha,hb]
  refine (v.twice hc _ _ _).bind (b':=2) ?_
  intro z
  refine FF'.byTag (decide (z.ref.root = y.root))
    (decide_eq_true_iff.trans (z.ref.same y)) (fun he => ?_) (fun _ => FF'.fail.pad)
  rw [←attached x y (Archive.read (positions t) x.idx ⟨y.idx,hy⟩) z he]
  rw [attached_eq x y _ _ ha (Archive.read (positions t) x.idx ⟨y.idx,hy⟩).1.1.property z he]
  exact FF'.label (view:=id) (attach x y (locate t x y hy).1
    (by rw [←ha];exact (Archive.read (positions t) x.idx ⟨y.idx,hy⟩).1.1.property) z he)

end Ports
end Queue
end Rank2.UniformForest
