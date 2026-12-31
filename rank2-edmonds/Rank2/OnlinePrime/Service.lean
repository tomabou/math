import Rank2.OnlinePrime.Flash
import Rank2.Prime.Supply

/-! The finite labels that are needed at run time are stored separately
from the source trees, which occur only as proof indices. -/
set_option autoImplicit false
namespace Rank2.OnlinePrime
open Internal Online _root_.Rank2.Prime
variable {d m : ℕ}

structure Tools (d m : ℕ) where
  o : Fin m
  base : Guard (Supply d m)
  multiply : EC base.spec.lib.multiply budget 4096
  probe : ∀ i, EC (base.spec.lib.probe i) budget 4096
  weight : ∀ r, EC (base.spec.weight r) budget 8192
  choose : EC base.spec.choose budget 1024

noncomputable abbrev Tools.input (s : Tools d m) : Supply d m :=
  ⟨s.o,s.base.spec.lib,s.base.spec.weight,s.base.spec.choose⟩

namespace Tools
variable (s : Tools d m)

def mul : EC s.input.lib.multiply budget 4096 := s.multiply
def ask (i : Fin m) : EC (s.input.lib.probe i) budget 4096 := s.probe i
def rule (r : Rule) : EC (s.input.weight r) budget 8192 := s.weight r
def pick : EC s.input.choose budget 1024 := s.choose

def signal {A : Wire} : EC (pass s.input.o (A:=A)) budget 16 := by
  change EC (pass s.o) _ _
  emit_ec

end Tools
end Rank2.OnlinePrime

