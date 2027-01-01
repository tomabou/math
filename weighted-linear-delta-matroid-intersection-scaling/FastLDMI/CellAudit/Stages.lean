import FastLDMI.CellAudit.Register
import FastLDMI.PressAudit.Delivered

/-! Every stored stage at the hardware solver has the direct operational implementation. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Slate Global.Finder Global.Spoke
noncomputable section

variable {V W K : Type} [DecidableEq V] [DecidableEq W] [Field K]
  {σ : Solver K}
variable [Fintype W] [DecidableEq K] {n : ℕ}

theorem Born.runs (R : Type) [Fintype R] [DecidableEq R] {x : Item V W K}
    (g : Born (fun _ => Falcon.solve n) x) {a b : Delivery.Stage W K}
    (h : x.pair = some (a,b)) : PressAudit.Runs R a ∧ PressAudit.Runs R b := by
  cases g with
  | leaf => contradiction
  | node v ω p D u _ =>
    let Z := fun i => (u i).cell
    let y := (Clay.accept (fin p.n) v ω (Falcon.solve n) p.sheet D Z).val
    change some (y.up,y.down) = some (a,b) at h
    have e := Option.some.inj h
    have ea : y.up = a := congrArg Prod.fst e
    have eb : y.down = b := congrArg Prod.snd e
    rw [← ea,← eb]
    exact PressAudit.accepted (R:=R) (fin p.n) v ω p.sheet n D Z

theorem Issued.runs (R : Type) [Fintype R] [DecidableEq R] {s : Delivery.Stage W K}
    (g : Issued (fun _ => Falcon.solve n) V s) : PressAudit.Runs R s := by
  obtain ⟨x,a,b,k,h⟩ := g
  have q := k.runs R (a:=a) (b:=b) rfl
  rcases h with rfl | rfl
  · exact q.1
  exact q.2

end
end FastLDMI.CellAudit
