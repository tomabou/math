import Rank2.Forest.Memory
import Rank2.Online.Address

set_option autoImplicit false
namespace Rank2.OnlineFeed
open Online Forest
variable {m p : ℕ}

/-- A specification order. A tree is identified by the index
of its root. -/
noncomputable instance nodeOrder (Y : Memory m p) : Address Y.nodes where
  span := m
  key j := (Y.forest.tree j).root.val
  lt j := (Y.forest.tree j).root.isLt
  inj := by
    intro i j h
    have hi := (Y.forest.tree i).mem
    have he : (Y.forest.tree i).root = (Y.forest.tree j).root := Fin.ext h
    rw [he] at hi
    exact Y.cover.unique hi (Y.forest.tree j).mem

end Rank2.OnlineFeed
