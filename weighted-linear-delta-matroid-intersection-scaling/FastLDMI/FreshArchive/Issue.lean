import FastLDMI.FreshArchive.Rates
import FastLDMI.PressAudit.Archive

/-! Composition with the original constructor and archive consumer. -/

namespace FastLDMI.FreshArchive
open LDMI Global Global.Finder Steps
open scoped Matrix

noncomputable section
variable {V U W R K : Type}

open PressAudit

private theorem reassoc {A B C : Type} (x : Pulse A) (f : A → Pulse B) (g : B → Pulse C) :
    ((x >>= f) >>= g) = (x >>= fun i => f i >>= g) := by
  have ext (p q : Pulse C) (v : p.val = q.val) (t : p.time = q.time) : p = q := by
    cases p
    cases q
    dsimp only at v t
    cases v
    cases t
    rfl
  apply ext
  · rfl
  simp only [Pulse.bind_val,Pulse.bind_time]
  omega

private theorem equal {A : Type} {p : Count A} {q : Pulse A} (e : Gives id p q) :
    p = charge q := (denotes_iff id p q).mpr e

variable [Field K] [DecidableEq U]

/-- Continuation of `Clay.consult` after both tables have been constructed. -/
def trial (a : Axis U) (v : Axis V) (w : Clay.Sheet V U W K)
    (solver : Heavy.Solver U K) (Z : V → Spoke.Cell V K) (D : List (W → K))
    (t : Slots U) (r : U → ℤ) := do
  let h ← Pulse.read w.e w.k
  let α ← Pulse.read w.x.q h
  let B ← Clay.gather a t r w.live w.side D
  let e ← Spoke.column v a w.e w.φ w.sons Z r α
  let g ← Pulse.fst e
  let f ← Pulse.snd e
  let y ← solver a w.k t B f w.b r α
  let _ ← Pulse.ref r
  let _ ← Pulse.ref t
  let _ ← Pulse.ref g
  Pulse.ref (Clay.Trial.mk t r g y)

variable [DecidableEq V] [DecidableEq W]

/-- The live-map copy goes straight to the archive builder. Neither
the sheet nor a writable reserve is passed back to the caller. -/
def issue (a : Axis U) (v : Axis V) (ω : Axis W) (solver : Heavy.Solver U K)
    (w : Clay.Sheet V U W K) (D : List (W → K)) (Z : V → Spoke.Cell V K) := do
  let t ← charge (Spoke.makeSlots a w.e w.x.m w.ind Z)
  let b ← events (rates a w.e w.x.m Z w.live)
  charge (do
    let y ← trial a v w solver Z D t b.1
    Archive.imprint a v ω w b.2 Z y)

theorem issue_ok (a : Axis U) (v : Axis V) (ω : Axis W) (solver : Heavy.Solver U K)
    (w : Clay.Sheet V U W K) (D : List (W → K)) (Z : V → Spoke.Cell V K) :
    issue a v ω solver w D Z = charge (do
      let y ← Clay.consult a v w solver Z D
      Clay.imprint a v ω w Z y) := by
  apply equal
  rw [issue,Clay.consult,reassoc]
  apply Gives.same
  intro t
  rw [reassoc]
  apply Gives.link (g := fun r => (r,w.live))
  · exact rates_ok _ _ _ _ _
  intro r
  exact ⟨rfl,rfl⟩

end
end FastLDMI.FreshArchive
