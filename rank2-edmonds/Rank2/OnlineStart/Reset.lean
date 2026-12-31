import Rank2.OnlineStart.Check
import Rank2.UniformForest.ByTag
import Rank2.UniformForest.Ruling

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineStart
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Circuit UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {Y : Memory m p} {D : Support m}
    {r : Road m} {l : Layout Y} {o : Queue.Ref Y}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {L : Bank A (Fin n) (Line m)} {Z : Bank A (Line m) (Fin p)}
    {x : Activation.Spots m p} {X : Pointers Y.forest.active p}

/-- A checked vector of row-pair certificates, indexed by the old roots. -/
structure Choice (Y : Memory m p) where
  entries : Entries Y
  legal : Memory.Preserves (values entries)

noncomputable def Choice.view (e : Choice Y) : Y.Remedy :=
  ⟨values e.entries,e.legal⟩

open scoped Classical in
@[macro_inline] def permit (l : Layout Y) (a : Entries Y) :
    FF' (A:=A) (if h : Memory.Preserves (values a) then
      Flow.label (⟨values a,h⟩ : Y.Remedy) else Flow.fail)
      Choice.view c (160*(m+1)+3) := by
  have he := check_ok l a
  rw [show 160*(m+1)+3 = 2+160*(m+1)+1 by omega]
  refine FF'.charge (check l a) (b:=160*(m+1)) ⟨he.work,Nat.eq_zero_of_le_zero he.peak⟩
    (a:=2) ?_
  refine FF'.byTag _ he.val (fun h => FF'.label (view:=Choice.view) ⟨a,h⟩) ?_
  exact fun _ => FF'.fail.pad (by decide)

@[macro_inline] def reset (l : Layout Y) (x : Activation.Spots m p) (hx : x.Model X)
    (h : ∀ i j, EC (Z i j) c b) (hc : 24+b+b ≤ c) :
    FF' (Y.reset Z X) Choice.view c (200*(m+1)) := by
  unfold Memory.reset
  exact ((all l (item l x hx h hc)).play.bind (permit l)).pad (by omega)

end Rank2.OnlineStart

