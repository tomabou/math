import FastLDMI.Audit.FiniteCargo.Feed
import FastLDMI.Global.Lineup.Visit

/-! Removal cannot add a register entry. The new script is bounded in the creation direction only, so arbitrary old scripts are allowed in a revision. -/

namespace FastLDMI.FiniteCargo
open LDMI Global Global.Slate Pulse
noncomputable section

variable {V W K : Type} {L : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K]
variable [Fintype V] [Fintype W] [DecidableEq K]

variable (p : Bool) (q : Passage.Device V W) (σ : Solver K) (m : V → V) (d : Seek.Mask V)
  {x : Cot.Physical V W K}

theorem Rows.act (h : Rows L x.1) {b : Manual.Entry V W K} {l : Manual.Script V W K}
    (g : p = true → Fits L (b::l)) :
    Rows L (Lineup.act p q σ m b l x).val.1 := by
  simp only [Lineup.act,bind_val,ref_val]
  cases b.run with
  | none =>
    cases p
    · exact h
    exact h.archive q.c.v b.hub b.rates (g rfl b List.mem_cons_self).1
  | some =>
    cases p
    · exact h
    simp only [Pulse.cases,test_val,↓reduceIte]
    exact Rows.create q σ (x:=x) h (b:=b) (S:=l) (g rfl)

theorem Rows.piece (h : Rows L x.1) {B : Manual.Script V W K}
    (g : p = true → Fits L B) :
    Rows L (Lineup.piece p q σ m d B x).val.1 := by
  rw [Lineup.piece,bind_val]
  cases e : (Lineup.trim d B).val with
  | nil => exact h
  | cons b l =>
    exact h.act p q σ m (x:=x) (b:=b) (l:=l) (fun a => e ▸ (g a).trim d)

theorem Rows.visit (h : Rows L x.1) {l : List (Manual.Script V W K)}
    (g : p = true → ∀ B ∈ l, Fits L B) :
    Rows L (Lineup.visit p q σ m d l x).val.1 := by
  induction l generalizing x with
  | nil => exact h
  | cons b l ih =>
    cases p
    · have e := h.piece false q σ m d (x:=x) (B:=b) (fun t => nomatch t)
      exact ih e (fun t => nomatch t)
    have k := ih h (fun e B j => g e B (List.mem_cons_of_mem _ j))
    exact k.piece true q σ m d (B:=b) (fun e => g e b List.mem_cons_self)

theorem Rows.run (h : Rows L x.1) {B : Manual.Script V W K}
    (g : p = true → Fits L B) :
    Rows L (Lineup.run p q σ m d B x).val.1 :=
  h.visit p q σ m d (l:=(Strip.make B).val) (fun e => (g e).groups)

end
end FastLDMI.FiniteCargo
