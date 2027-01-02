import NR15.Flag.CopperBench
/-! Exposing the wire answer and unfiltered trial incurs no
second solver call. The relation includes the solver's actual run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Copper
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered NR15.Root.DNS

open NR15.Root NR15.Root.Loom NR15.Root.Flag

abbrev Reply (F : Type) := (Roster.Sheet F × Mem F) × Mem ℕ × Bundle.Block F
def relay (u : Bench F) := Deck.deliver (request u)
def result (u : Bench F) (s : Package F) : Reply F :=
  ((Relay.answer (relay u) s,basis u),Relay.labels (relay u),Relay.done (relay u) s)
def Runs (J : Relay.Solver F) (u : Bench F) (y : Reply F) (t : ℝ) :=
  ∃ n s w, J.Runs (Relay.request (relay u)) s n ∧
    (n:ℝ) ≤ t ∧ Relay.Cost (relay u) s w t ∧ (cost u:ℝ) ≤ t ∧ result u s = y

theorem bill (J : Relay.Solver F) : Bill F (Runs J) := by
  apply Bill.uniform
  intro I u y T h
  choose n s w m a v d e using h
  have t : Budget T := fun i => (v i).lo
  have f := paid_deliver t d
  have k : Paid F u (relay ∘ u) T :=
    f.fst.seq (Deck.paid_deliver t (fun i => (Nat.cast_le.mpr
      (show Deck.length (source (u i)) ≤ cost (u i) by unfold cost;omega)).trans (d i)))
  have p := (Relay.paid_request (fun i => (v i).toSized)).seq
    (J.pay.paid (b:=s) (fun i => ⟨n i,m i,a i⟩))
  have b : Paid F u (fun i => Relay.answer (relay (u i)) (s i)) T :=
    k.snd.snd.fst.fst.pair (k.seq p)
  exact ((b.pair f.snd).pair (k.snd.snd.snd.fst.pair
    (k.seq (Relay.paid_done v p)))).congr e

end NR15.Flag.Aux.Copper
