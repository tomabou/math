import NR53.InitLabStartInterface
import NR53.MynaCosts

/-! At the first visit both trees use the width computed from the compressed launch. Positivity and the available time for the order follow from a complete reference interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Incremental
open Finset Front Front.Look Front.Look.ScanEnv Front.Look.ScanEnv.Initial
open Skew Skew.Hubs Wedge Reserve Reserve.Strand Front.Archive.Wide
variable {F X : Type} [Field F] [DecidableEq F]
  {a : Track F} {I : Type*} {T : I → ℝ} {n k i j N : ℕ}
  {s : Front.Archive.Wide.Seed F} {x : Cabinet F}
  {U H : Type} [Fintype U] {D : Family F (Fin a.wide) U}
  {R : Hubs D H} {P : H → FamilyOut F (Fin a.wide)}
  {w : Look R a.start P} {A : PriceIndex} {v : Continuation F}
variable {u : Track.StartCode F} {J : Issuer F} {π : Alarm.Relay.Scan F}
    {γ : Device F} {hist : Mem Alarm.Relay.State} {δ : ℝ} {K C t : ℕ}
    {b : Forward F} {c : BoardCode F}
    {p : Scanner F} {o : Initial.Recorder F} {r : Rates.Program F}

def firstProcess (a : Track F) (s : Front.Archive.Wide.Seed F) (π : Alarm.Relay.Scan F)
    (γ : Device F) (hist : Mem Alarm.Relay.State) : Process F :=
  ⟨⟨a,π,γ,hist⟩,s,Width.width a⟩

theorem first_valid (h : Full J a) (f : Alarm.Relay.Performs π k)
    (g : a.CorePath δ π γ a.depthLimit u b c K hist)
    (d : Primitive s a.wide (thin a.start).2) :
    Valid (firstProcess a s π γ hist) b c :=
  ⟨runs_of_path h.recorded f g,d⟩

theorem first_positive (h : Full J a) : 0 < a.stops := by
  apply Nat.pos_of_ne_zero
  intro e
  have t := h.finished
  rw [e] at t
  exact (Nat.ne_of_gt h.entry.positive) t

theorem first_aligned (w : Look R a.start P) (h : Full J a)
    (f : Alarm.Relay.Performs π k) : w.AlignedSteps a.ranking (a.stops - (0+1)) := by
  have e := Initial.aligned w h.entry (Track.starts h.toExposed f).2
  rw [rec_len] at e
  exact w.aligned_mono e (Nat.sub_le _ _)

theorem first_along (w : Look R a.start P) (h : Full J a) :
    Along w a.start (10*Width.width a) :=
  along_first w h.order (Width.enough a)

theorem first_safe (h : Full J a) (f : Alarm.Relay.Performs π k)
    (l : slotSafe (startLevel a) (startLimit a) a.wide v) :
    slotSafe (startLevel a) (a.stops - (0+1)) a.wide v :=
  shorter l ((Nat.sub_le _ _).trans (Width.stops h.toSound f))

end NR53.Phys.Uncut.Timeline.Track.Incremental
