import Rank2.Forest.BristlePoll
import Rank2.Forest.RootAddress

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineFeed
open Online
open Forest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {p t : ℕ}

variable [Fintype I] [Address I]

noncomputable def position (ht : t = Fintype.card I) (i : Fin t) : I :=
  (Online.ordered (Finset.univ : Finset I)).get ⟨i.val,by simpa [← ht] using i.isLt⟩

theorem onto (ht : t = Fintype.card I) : Function.Surjective (position ht) := by
  intro x
  have hx : x ∈ Online.ordered (Finset.univ : Finset I) := by simp
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
  refine ⟨⟨i.val,by simpa [ht] using i.isLt⟩,?_⟩
  exact hi

end Rank2.OnlineFeed

