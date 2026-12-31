import NR53.TieLabMidBalance

/-! Compute the observation mask and emit it alongside the settled surface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Center
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n N : ℕ}
open Repair.Actual Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
  {E : ℕ} {z : Data F}
open Restart Refill Postorder.Split Contacts.Remap Restitch
variable {T : I → ℝ} {Q : I → ℕ} {m : I → Sheet F} {b : I → Raise.Done F}
  {x : I → Data F} {Y : Sheet F} {out : Raise.Done F}
open Phys.Reader
variable {M : ℕ}
variable {mark : Mem Bool} {ℓ : I → Mem Bool}
  {z₀ : I → Data F}

/-! Use the same certified solver for a supplied mask or a fresh observation. -/
def admissible (z : Data F) (mark : Mem Bool) (M : ℕ) :=
  ∃ N ≤ M, ∃ h : ℕ, ∃ A : Mat F z.1.1.1 z.1.1.2,
    ∃ c : Fin z.1.1.2 → ℤ, ∃ L : Prices z.1.1.1 h, Enter z.1 z.2 mark N A c L

theorem admissible.budgeted (e : admissible z mark M) (issuer : Issuer F)
    (g : Forest.Solves solver) (m : 165 ≤ M) (E : ℕ) :
    Budgeted solver z.1 z.2 mark E M := by
  obtain ⟨_,k,_,_,_,_,u⟩ := e
  exact u.budgeted issuer g k m E

/-! Allow the space and delay of the repricing procedure to vary with each input. -/
section
variable {M₀ : I → ℕ}

section
variable (e : ∀ i, Budgeted solver (x i).1 (x i).2 (ℓ i) E (M₀ i))
  (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
  (d₀ : 0 < δ) (u₀ : δ ≤ 1/2) (g : Forest.Solves solver)

include e v d₀ u₀ g

theorem variable_lower :
    Paced F (fun i => (Feed.flatten (x i),ℓ i))
      (fun i => lower solver (x i).1 (x i).2 (ℓ i))
      (fun i => amount E (M₀ i) (x i)) (fun i => 8*logFactor (M₀ i)) := by
  have p : Budget (fun i => amount E (M₀ i) (x i)) := fun i => (e i).min
  let z := fun i => (Feed.flatten (x i),ℓ i)
  exact ((fixed_ready.paid z p).paced _).seq
    (Middle.paced_report (solver:=solver) (fun i => (e i).core) Feed.twelfth v d₀ u₀ g)

theorem joint :
    Paced F (fun i => (Feed.flatten (x i),ℓ i))
      (fun i => settled solver (x i).1 (x i).2 (ℓ i))
      (fun i => amount E (M₀ i) (x i)) (fun i => 8*logFactor (M₀ i)) := by
  let z := fun i => (Feed.flatten (x i),ℓ i)
  let t := fun i => amount E (M₀ i) (x i)
  let q := fun i : I => 8*logFactor (M₀ i)
  have b : Budget t := fun i => (e i).min
  have p := Paced.input (F:=F) (a:=z) (T:=t) (Q:=q)
  have r := p.fst.thenFixed (Feed.fixed_bare.seq Feed.fixed_frame) b
  have y := (r.pair (variable_lower e v d₀ u₀ g)).seq
    (Feed.paced_station (m:=fun i => Feed.frame (x i).1 (x i).2)
      (b:=fun i => lower solver (x i).1 (x i).2 (ℓ i)) Feed.twelfth
      (fun i => (e i).status) (fun i => (e i).post) (fun i => (e i).delay))
  exact (p.fst.snd.fst.pair y.fst).pair y.snd

end

/-! One uniform program for all input sizes with an explicit logarithmic access depth. -/
theorem uniform (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
    (d₀ : 0 < δ) (u₀ : δ ≤ 1/2) (g : Forest.Solves solver)
    (m : ∀ i, 165 ≤ M₀ i) (e : ∀ i, admissible (x i) (ℓ i) (M₀ i)) :
    Paced F (fun i => (Feed.flatten (x i),ℓ i))
      (fun i => settled solver (x i).1 (x i).2 (ℓ i))
      (fun i => amount E (M₀ i) (x i)) (fun i => logFactor (M₀ i)) :=
  Wide.scale_delay (joint (fun i => (e i).budgeted issuer g (m i) E) v d₀ u₀ g)
    8 (fun _ => le_rfl)

end

end NR53.Branched.Rescan.Renew.Center
