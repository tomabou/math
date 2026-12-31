import Rank2.UniformForest.Routing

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


structure Bare (m p : ℕ) where
  arm : Line m
  u : Fin m
  v : Fin m
  full : Mark (Fin p) u v
  part : Mark (Fin p) u v

@[macro_inline] def keepSlip (i : Route routes)
    (s : Slip Y i.1 i.2.val) : Bare m p :=
  ⟨s.arm,s.memo.u,s.memo.v,s.memo.full,s.memo.part⟩

theorem keep_inj (i : Route routes) : Function.Injective (keepSlip i) := by
  rintro ⟨a,_,⟨u,v,_,_,_,f,g⟩⟩ ⟨a',_,⟨u',v',_,_,_,f',g'⟩⟩ h
  cases (show (Bare.mk a u v f g : Bare m p) = Bare.mk a' u' v' f' g' from h)
  rfl

variable (t : Positions Y) (x y : Ref Y)
    (hy : y.idx ∈ counts t x.idx)

theorem not_empty (hy : y.idx ∈ counts t x.idx) :
    ∃ z, positions t x.idx y.idx = some z :=
  ⟨Archive.read (positions t) x.idx ⟨y.idx,hy⟩,(Option.some_get _).symm⟩

include hy in
theorem lookup :
    t.data.get (address x.root y.root) =
    some (coordinate (Archive.read (positions t) x.idx ⟨y.idx,hy⟩).1,
      coordinate (Archive.read (positions t) x.idx ⟨y.idx,hy⟩).2) := by
  rw [x.ok,y.ok]
  change t.data.get (slot Y (x.idx,y.idx)) = _
  rw [Parallel.Contents.correct]

  change (positions t x.idx y.idx).map _ = _
  exact congrArg (Option.map (fun z : Archive.Position Y x.idx y.idx =>
    (coordinate z.1, coordinate z.2))) (Option.some_get _).symm

@[macro_inline] def locate (hy : y.idx ∈ counts t x.idx) : Line m × Line m :=
  (t.data.get (address x.root y.root)).get (by rw [lookup t x y hy];rfl)

include hy in
theorem located : locate t x y hy =
    (coord (Archive.read (positions t) x.idx ⟨y.idx,hy⟩).1,
     coord (Archive.read (positions t) x.idx ⟨y.idx,hy⟩).2) :=
  Option.some.inj ((Option.some_get _).trans (lookup t x y hy))

end Ports
end Queue
end Rank2.UniformForest
