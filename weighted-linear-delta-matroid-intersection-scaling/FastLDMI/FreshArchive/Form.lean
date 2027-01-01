import FastLDMI.FreshArchive.Build
import FastLDMI.Global.Passage.Form

/-! Retain the paid stream-to-matrix and segment operations around the new emitter. -/

namespace FastLDMI.FreshArchive
open LDMI Global Global.Finder Steps
open scoped Matrix

noncomputable section
variable {V U W R K : Type}

open PressAudit Delivery
variable {α σ : Type} [Field K] [DecidableEq V] [DecidableEq U] [DecidableEq W] [DecidableEq K]


theorem next_ok {A B : Type} {u : Count A} {v : Pulse A} {f : A → Count B} {g : A → Pulse B}
    (e : u = charge v) (s : ∀ t, f t = charge (g t)) :
    (u >>= f) = charge (v >>= g) := by
  rw [e, show f = fun t => charge (g t) from funext s]
  rfl

def form (T : MM.Seed) (e : Axis U) (M d : ℕ) (H : List Tag) (Y : Finset U)
    (f : Emit α U K σ) (p : Feed.Stream α U K) (μ : σ) (X Z : Matrix U U K) := do
  let h ← stream T e M d H Y f (d+1) p μ
  let l ← charge (Pulse.fst h)
  let ζ ← charge (Pulse.snd h)
  let r ← charge (Tape.cover T e M d H Y l X Z)
  charge (Pulse.join ζ r)

theorem form_ok (T : MM.Seed) (e : Axis U) (M d : ℕ) (H : List Tag) (Y : Finset U)
    {f : Emit α U K σ} {g : Feed.Emitter α U K σ} (h : ∀ p x, f p x = charge (g p x))
    (p : Feed.Stream α U K) (μ : σ) (X Z : Matrix U U K) :
    form T e M d H Y f p μ X Z = charge (Tape.form T e M d H Y g p μ X Z) := by
  unfold form Tape.form
  refine next_ok (stream_ok T e M d H Y h (d+1) p μ) (fun w => ?_)
  refine next_ok rfl (fun l => ?_)
  refine next_ok rfl (fun ζ => ?_)
  refine next_ok rfl (fun r => ?_)
  rfl

def create (q : Passage.Device V W) (solver : Slate.Solver K) (b : Manual.Entry V W K)
    (S : Manual.Script V W K) (x : Cot.Physical V W K) := do
  let c ← charge (Pulse.ref b.scope)
  let y ← charge (Passage.marks q.ω q.c.d c)
  let l ← charge (Pulse.cons b S)
  let r ← charge (Pulse.fst x)
  let z ← charge (Pulse.snd x)
  let A ← charge (Pulse.fst z)
  let B ← charge (Pulse.snd z)
  let t ← charge (Passage.dispatch B l [])
  form q.seed q.ω q.base q.bits q.tags y (emitter q.c.v q.ω solver) t r A B

theorem create_ok (q : Passage.Device V W) (solver : Slate.Solver K) (b : Manual.Entry V W K)
    (S : Manual.Script V W K) (x : Cot.Physical V W K) :
    create q solver b S x = charge (Passage.create q solver b S x) := by
  unfold create Passage.create
  refine next_ok rfl (fun c => ?_)
  refine next_ok rfl (fun y => ?_)
  refine next_ok rfl (fun l => ?_)
  refine next_ok rfl (fun r => ?_)
  refine next_ok rfl (fun z => ?_)
  refine next_ok rfl (fun A => ?_)
  refine next_ok rfl (fun B => ?_)
  refine next_ok rfl (fun t => ?_)
  exact form_ok q.seed q.ω q.base q.bits q.tags y (emitter_ok q.c.v q.ω solver) t r A B

end
end FastLDMI.FreshArchive
