import FastLDMI.TS2.Plant.Request
import FastLDMI.TS2.Program.Task

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section

namespace Plant

/-- Both modes use the same paid postorder generator, compact state,
and time-divided command interpreter. Ordinary mode emits the terminal
rows of the entire forest. Weighted mode returns the record of one tree. -/
def code : Code where
  ordinary := fun _ _ _ _ _ _ N _ o => Program.ordinary N o
  weighted := fun _ _ _ _ _ _ ι N a o => Program.task ⟨ι⟩ a N o

theorem valid : code.Valid := by
  constructor
  · intro V K _ _ _ _ N a E T o h b p k v u P s L r i z
    exact Program.ordinary_ok h b p k v u r i z
  · intro V K _ _ _ _ ι N a o
    exact Program.det ⟨ι⟩ a N o
  intro V K _ _ _ _ ι N a E T f c o p n j y e
  exact Program.verified ⟨ι⟩ p n j y e

theorem built : Built := ⟨code,valid⟩

end Plant

end
end FastLDMI.TS2
