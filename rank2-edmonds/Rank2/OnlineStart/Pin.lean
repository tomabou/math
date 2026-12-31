import Rank2.UniformForest.Assemble
import Rank2.UniformForest.Promote
import Rank2.UniformForest.Identity
import Rank2.UniformForest.RootSweep
import Rank2.Forest.Reset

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

/-- Codes for the optional sealed pair produced by the row-minor scan. -/
def Admissible (D : Support m) : Option (UniformForest.Receipt m p) → Prop
  | none => True
  | some (.two i j _ _) => D i.1 = true ∧ D j.1 = true
  | _ => False

abbrev Valid (D : Support m) (p : ℕ) :=
  {t : Option (UniformForest.Receipt m p) // Admissible D t}

def unpack : Valid D p → Option (Seal D (Fin p))
  | ⟨none,_⟩ => none
  | ⟨some (.two i j c d),h⟩ => some (.two i j c d h.1 h.2)

theorem unpacked (a : Valid D p) : OrBlank (unpack a) a.val := by
  rcases a with ⟨_|(_|_|_),h⟩
  · rfl
  · exact ⟨_,rfl,rfl⟩
  · contradiction
  · contradiction

variable {z : Fin m}

@[macro_inline] def make (hr : r.Fits D) (hz : D z = true) (i : Fin 2)
    (a : Fin p) (v : Activation.Inlet id Z c b) (j : Challenge.Cell (count D) (Fintype.card (Fin p))) :
    Valid D p :=
  ⟨some (.two (z,i) (Screening.point hr j.1,j.2.1) a (Screening.number v j.2.2)),
    hz, Screening.belongs hr _⟩

theorem make_ok (hr : r.Fits D) (hz : D z = true) (i : Fin 2)
    (a : Fin p) (v : Activation.Inlet id Z c b) (j : Challenge.Cell (count D) (Fintype.card (Fin p))) :
    let t := Challenge.decode D (id : Fin p → Fin p) j
    unpack (make hr hz i a v j) =
      some (.two (z,i) (Challenge.row t) a t.2.2 hz t.1.property) := by
  dsimp only [unpack,make,Challenge.decode,Challenge.row]
  simp only [Screening.point_eq,Screening.number_eq];rfl

end Rank2.OnlineStart

