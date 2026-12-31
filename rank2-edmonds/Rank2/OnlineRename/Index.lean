import Rank2.OnlineStrips.Girder
import Rank2.Forest.RenameRegisters
import Rank2.OnlineFrame.Ranges

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRename
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest OnlineFrame OnlineStrips
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {s : Lane m p} {Y : Memory m p}
    {e : I → Line m} {r : Registers A s d n} {W : Support m}
    {key : Address I}

/-- Full runtime information for a linearly ordered row index. -/
structure Indexed (I : Type) (key : Address I) extends Girder I key where
  numbering : Numbered I
  ranked : @Ranked I numbering key

theorem ordinal_order [Fintype I] [Numbered I] [Address I] [Ranked I] :
    (Numbered.ordinal I).symm = Rename.order I := by
  ext i
  change _ = OnlineFeed.position rfl i
  unfold OnlineFeed.position
  rw [List.get_eq_getElem]
  simp only [← Ranked.listed,List.getElem_ofFn]
  rfl

/-- Order and inverse order are both obtained by mixed-radix arithmetic. -/
@[macro_inline] def indexOrder [Fintype I] (u : Indexed I key) :
    {q : Fin (Fintype.card I) ≃ I // q = @Rename.order I _ key} :=
  ⟨(@Numbered.ordinal I u.numbering _).symm,@ordinal_order I _ u.numbering key u.ranked⟩

theorem size [Fintype I] (u : Indexed I key) :
    u.numbering.size = Fintype.card I := @Numbered.size_card I u.numbering _

end Rank2.OnlineRename

