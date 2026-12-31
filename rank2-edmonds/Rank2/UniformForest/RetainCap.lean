import Rank2.UniformForest.ControlCap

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


open Archive

theorem at_size (h : K → ℕ) (x : A K) (l : Archive.Positions Y) (i : Y.nodes) :
    Neutral h (fromSize (A:=A) l i) (x,GroupWrite.size Y) (quota l i) := by
  let y : Both A (GroupWrite.Directory Y.nodes) K := (x,GroupWrite.size Y)
  change Returns h _ y (quota l i) y
  unfold fromSize Flow.keep
  refine Returns.after (x:=(y,GroupWrite.size Y i)) ⟨rfl,rfl⟩ ?_
  refine (Returns.walk h y (available l i) (serial (priority Y)) (GroupWrite.size Y i)).bind ?_
  exact Neutral.label ..

theorem retain (h : K → ℕ) (x : A K) (l : Archive.Positions Y) :
    Neutral h (retainCounted l) x (quota l) := by
  unfold retainCounted
  exact keep id (sizes h x Y) (Neutral.collect (u:=quota l) (at_size h x l))

end Ports
end Queue
end Rank2.UniformForest
