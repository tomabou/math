import GMP.Vault.Desk
import GMP.Panels.Thick.Signed

/-! # An evaluator for a fixed number of coordinates -/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}


variable {F : Thick.Device W Data} {ask : Shelf.Get W} {u : Records.Desk (Machine F)}

structure Service (F : Thick.Device W Data) where
  total : Thick.Total F F.cost
  signs : Thick.Signed F
  bound : ℕ
  pay : Formulas W bound
  overhead : ℕ
  calls : ∀ x, ((askCode F).run x).2 ≤ overhead
  engine : Depth.Engine (source F calls) (read_view F) (feed F total pay)

theorem service (total : Thick.Total F F.cost) (sgn : Thick.Signed F) : Nonempty (Service F) := by
  obtain ⟨b,pay⟩ := formulas W
  obtain ⟨c,calls⟩ := (askCode F).bounded
  obtain ⟨engine⟩ := Depth.compile (source F calls) (read_view F) (feed F total pay)
  exact ⟨total,sgn,b,pay,c,calls,engine⟩

namespace Service
variable (cpu : Service F)

def control (step : Posts.Step cpu.engine.sys) : Posts.Control cpu.engine.sys :=
  ⟨(currentShelf F).lift (Console.decode F 1),Records.computed (route F),step⟩

def driver (put : Posts.Writer (Desk F)) :=
  cpu.control (Posts.write cpu.engine.sys put)

def dispatch (put : Posts.Writer (Desk F)) :=
  (cpu.driver put).service Tracks.blank Tracks.badge_scalar

def scope := Console.Focus.posts cpu.engine.sys (currentDesk F)

def contact := Console.mount F cpu.scope

end Service
end GMP.Vault
