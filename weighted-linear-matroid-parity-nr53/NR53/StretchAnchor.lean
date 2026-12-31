import NR53.ClockShortMarks
import NR53.RelayBatch
import NR53.EntryReadBill

/-! A fixed origin and a running time counter describe arbitrarily many consecutive intervals between changes of speed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pulse.Journal.Stream
open EchoCheck Wires
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open Alarm
variable {B : Grid F} {r : Alarm.Record} {z : Cabinet F}

variable {p : Stamp} {i t : ℕ} {m : Reply F} {π : Alarm.Plan}

def addTime (p : Stamp) (t : ℕ) : Stamp :=
  (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2+t)

def beginAt (z : Cabinet F) : Stamp :=
  ((before z).1,(before z).2.1,(before z).2.2.1,z.1.1.2.1,z.1.1.1.2,0)

structure Represents (p : Stamp) (z : Cabinet F) : Prop where
  dims : p.1 = z.1.1.1.1.1
  keys : pins p = pins (before z)
  marks : ∀ i < z.1.1.1.1.1.1, group p i = markAt (contact z) i
  rates : speed p = speed (before z)
  base : origin p = z.1.1.2.1
  quotes : ∀ i < z.1.1.1.1.1.1, price p i = z.1.1.1.2 i

theorem initially (z : Cabinet F) : Represents (beginAt z) z := by
  refine ⟨rfl,rfl,fun _ _ => rfl,rfl,by simp [origin,beginAt],?_⟩
  intro i _
  simp [price,beginAt]

theorem add_origin (p : Stamp) (t : ℕ) : origin (addTime p t) = origin p-(t:ℤ) := by
  simp only [origin,addTime,Nat.cast_add];omega

theorem add_price (p : Stamp) (t i : ℕ) :
    price (addTime p t) i = price p i + (t:ℤ)*(speed p i).2 := by
  simp [addTime,price,speed,add_mul,add_assoc]

namespace Represents

variable (g : Represents p z)
include g

theorem velocity (l : i < z.1.1.1.1.1.1) :
    (speed p i).2 = rateAt (contact z) i := by
  rw [g.rates]
  simp [speed,before,tap,tab_in _ _ l]

theorem finish (l : i < z.1.1.1.1.1.1) :
    price (addTime p (elapsed z)) i = price (before z) i := by
  rw [add_price,g.quotes i l,g.velocity l]
  simp [price,before,speed,tap,tab_in _ _ l]

end Represents

end NR53.Front.Pulse.Journal.Stream
