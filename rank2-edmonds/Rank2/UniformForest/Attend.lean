import Rank2.UniformForest.Streams
import Rank2.UniformForest.Chart

/-! Expose the physical directory of one tree as a scan of its matrix
rows, including both local coordinates. -/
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


namespace Layout

@[macro_inline] def members (v : Layout Y) (o : Ref Y) :
    Stream (Members (Y.forest.set o.idx)) :=
  let r := v.road o
  ⟨r.size,fun i => ⟨r.point i,((v.fits o) _).mp (r.valid.belongs _ _).1⟩⟩

theorem members_sorted (v : Layout Y) (o : Ref Y) :
    (v.members o).Sorted (fun a => a.val.val) := by
  let r := v.road o
  constructor
  · exact r.valid.increasing r.bucket
  rintro ⟨i,hi⟩
  obtain ⟨a,ha⟩ := r.valid.occurrence r.bucket (((v.fits o) i).mpr hi)
  exact ⟨a,Subtype.ext ha⟩

@[macro_inline] def lines (v : Layout Y) (o : Ref Y) :
    Stream (WithinLine (Y.forest.set o.idx)) :=
  (v.members o).plane ⟨2,id⟩

theorem lines_sorted (v : Layout Y) (o : Ref Y) :
    (v.lines o).Sorted (columnKey ∘ coord) :=
  Stream.plane_sorted (v.members_sorted o)

end Layout
end Queue
end Rank2.UniformForest
