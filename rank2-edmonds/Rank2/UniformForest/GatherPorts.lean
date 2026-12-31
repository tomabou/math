import Rank2.UniformForest.Find
import Rank2.UniformForest.TransferSlips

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


abbrev Envelopes (Y : Memory m p) := Direct.Boxes m (Option (Entry Y))

noncomputable def second (a : Envelopes Y) : Fin m → Option (Ticket Y) :=
  Direct.result (fun _ => Option.map Entry.view) a

def full (m : ℕ) : Columns (id : Line m → Line m) :=
  ⟨(Stream.mk m id).plane ⟨2,id⟩,
    Stream.plane_sorted (Stream.fin_sorted m),id,fun _ => rfl⟩

@[macro_inline] def gather (t : Chart s c b)
    (h : ∀ i j, EC (z₂ i j) c w) (hc : 2*b+w+528 ≤ c) :
    FF' (Archive.gather s z₂) second c (m*(24+3)+51*m+16) :=
  Direct.together (t.secondary (full m) h hc)

@[macro_inline] def badgeAt (a : Envelopes Y) (i : Fin m) : Option (Entrance m p) :=
  ((a.data.get i).get (a.full i)).map fun z => ⟨z.1,badge true z.2.memo⟩

theorem badgeAt_eq (a : Envelopes Y) (i : Fin m) :
    badgeAt a i = (second a i).map Archive.entry := by
  change ((a.data.get i).get _).map _ = (((a.data.get i).get _).map Entry.view).map _
  rw [Option.map_map]
  rfl

end Ports
end Queue
end Rank2.UniformForest
