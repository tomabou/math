import NR53.MartinStop

/-! Concrete values on the interface of the current stop. The reference state is transported along its index only in the specification. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Incremental
open Finset Front Front.Look Front.Look.ScanEnv Front.Look.ScanEnv.Initial
open Front.Archive.Wide Alarm Skew Skew.Hubs Wedge Phys.Bands
open Reserve Reserve.Strand OrderTree Front.Pulse.Journal
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {a : Track F} {j n m i k s l t d K C N : ℕ} {J : Issuer F}
  {g : Device F} {π : Alarm.Relay.Scan F} {R : Mem Alarm.Relay.State} {δ : ℝ}
  {p : StartCode F} {b : Forward F} {c : BoardCode F}
  {x old : Cabinet F} {U H : Type} [Fintype U] {D : Family F (Fin n) U}
  {L : Hubs D H} {P : H → FamilyOut F (Fin n)} {w : Look L x P}
  {ρ : Fin n → ℕ} {S : Finset ℕ} {base : Mem ℕ} {v : Continuation F}
  {e : Ids} {u : Reserve.Strand.Shears F} {q : Initial.Ledger F}
  {r : Mem F} {h : Mem (Pile F)} {A : PriceIndex}
variable {z : Process F} {o : Recorder F} {f : Rates.Program F} {i₀ : Visit z j}
variable {a₁ : I → X} {a₂ : I → Y} {τ : I → ℕ}

theorem Visit.expires (i : Visit z j) (o : Recorder F) :
    (o.deadline.run i.waiting).1 = i.limit := (o.earliest i.history.dates).1

theorem Visit.listed (i : Visit z j) (o : Recorder F) :
    Log.Listed (i.roots o) i.w.openingRoots ∧ (i.roots o).1 = i.w.openingRoots.card :=
  ⟨(o.listed i.history.dates).1,(o.listed i.history.dates).2.1⟩

theorem Visit.released (i : Visit z j) (o : Recorder F) (h : Valid z b c) :
    Releases i.w (i.items o).1 ∧ HeaderReads i.w (i.items o).2 ∧ ReadsCoeff i.w (i.items o).2 :=
  present_ok h.keys i.history.dates.cold i.index.counts.1 i.fillers (i.listed o).1

theorem Visit.elapsed_eq (i : Visit z j) (h : Valid z b c) :
    (z.hist (j+1)).2.1 = elapsed i.x := by
  rw [i.stamp]
  exact h.elapsed_eq _ i.lt

theorem Visit.message (i : Visit z j) (h : Valid z b c) :
    Output (dial z.a.start) i.x (z.record j) := by
  rw [i.stamp]
  exact h.reports _ i.lt

theorem Visit.fixedRows (i : Visit z j) (o : Recorder F) (h : Valid z b c) :
    showRows (i.patch o) = repaired (hopBack i.x) := by
  have d := i.released o h
  exact rows_eq i.index i.coefficients i.row d.2.2 d.1 d.2.1 (i.message h)

theorem Visit.enters (i : Visit z j) (h : Valid z b c) :
    enteringEdits i.entry = z.a.approach z.π z.dev j := by
  obtain ⟨_,p⟩ := h.source
  obtain ⟨_,f⟩ := h.scan
  cases i with
  | mk lt x stamp _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ _ _ u e =>
    subst x
    exact first_exact p f lt z.dev a u e

theorem Visit.leaves (i : Visit z j) (o : Recorder F) (h : Valid z b c) :
    leavingEdits (i.exit o) = z.a.retreat z.π z.dev j := by
  obtain ⟨_,p⟩ := h.source
  obtain ⟨_,f⟩ := h.scan
  have r := i.released o h
  cases i with
  | mk lt x stamp _ _ _ _ _ _ _ _ _ _ _ _ _ _ a =>
    subst x
    exact second_exact p f lt z.dev a r.1 r.2.2

end NR53.Phys.Uncut.Timeline.Track.Incremental
