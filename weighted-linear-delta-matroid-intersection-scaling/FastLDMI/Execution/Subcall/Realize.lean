import FastLDMI.Execution.Subcall.Display

/-! # A single relation covering initialization, local steps and service execution -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
  {e : Boundary.Op m i K} {t : Boundary.Stream m i K} {l : List Token}
  {w : List CallTree.Piece}

open CallTree

theorem fromBlock {v : Piece} (a : Boundary.Block p v t) {j : Job} (h : job v = some j) :
    Service p j.op := by
  cases a with
  | unit r => cases v <;> simp [job,simple] at h r
  | localRun => cases h
  | service r d =>
    cases h
    exact r

theorem fromReplay (a : Boundary.Replay p w t) :
    ∀ j ∈ jobs w, Service p j.op := by
  intro j h
  obtain ⟨v,u,r⟩ := List.mem_filterMap.mp h
  clear h
  induction a with
  | nil => cases u
  | cons x _ ih =>
    rcases List.mem_cons.mp u with e | e
    · subst v
      exact fromBlock x r
    · exact ih e

/-- Generation uses no candidate clock or bound. -/
def Realize (b : Book p) (w : List Piece) (l : List Token) :=
  ∃ t, Boundary.Replay p w t ∧ Display b t l

theorem generate (b : Book p) (a : Boundary.Certified p w) : ∃ l, Realize b w l := by
  obtain ⟨t,f⟩ := a.complete
  obtain ⟨l,g⟩ := build b (t:=t) (by rw [f.projections.1];exact fromReplay f)
  exact ⟨l,t,f,g⟩

theorem Realize.same_time (h : Realize b w l) : clock l = duration w := by
  obtain ⟨t,f,g⟩ := h
  exact g.clock.trans f.exact

theorem Realize.same_inputs (h : Realize b w l) : l.filterMap Token.external = CallTree.units w := by
  obtain ⟨t,f,g⟩ := h
  exact g.external.trans f.projections.2

theorem Realize.interval (h : Realize b w l) {j : Job} (u : j ∈ jobs w) :
    ∃ a r z, b.Receipt j r ∧ l = a ++ r.map token ++ z := by
  obtain ⟨t,f,g⟩ := h
  rw [← f.projections.1] at u
  obtain ⟨e,m,r⟩ := List.mem_filterMap.mp u
  cases e <;> simp [Boundary.call] at r
  subst_vars
  exact g.segment m

end
end FastLDMI.Subcalls
