import FastLDMI.PressAudit.Route
import FastLDMI.Global.Clay.Accept

/-! Using the second bank in the actual allocation and installation routine. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
namespace Archive
variable [DecidableEq U]

/-- The first argument is only used as a read-only reference in the
returned layout. All stores by `Clay.take` target the second bank. -/
def allocate (live reserve : U → W) (back : W → U)
    (pool : List W) (m : Heavy.Machine U K) := do
  let d ← Pulse.ref m.special
  let u ← Clay.take reserve d pool
  let f ← Pulse.ref live
  let g ← Pulse.ref back
  Pulse.ref (Press.Layout.mk f g u)

theorem allocate_ok (live reserve : U → W) (back : W → U)
    (pool : List W) (m : Heavy.Machine U K) (h : reserve = live) :
    allocate live reserve back pool m = Clay.allocate live back pool m := by
  subst reserve
  rfl

theorem retained (live reserve : U → W) (back : W → U)
    (pool : List W) (m : Heavy.Machine U K) :
    let d := (allocate live reserve back pool m).val
    d.live = live ∧ d.archive = (Clay.take reserve m.special pool).val := ⟨rfl,rfl⟩

variable [DecidableEq V] [DecidableEq W] [Field K]

def imprint (a : Axis U) (v : Axis V) (ω : Axis W) (w : Clay.Sheet V U W K)
    (reserve : U → W) (Z : V → Spoke.Cell V K) (y : Clay.Trial U K) := do
  let h ← Pulse.read w.e w.k
  let α ← Pulse.read w.x.q h
  let s ← Pulse.ref y.slots
  let r ← Pulse.ref y.rates
  let g ← Pulse.ref y.probe
  let m ← Pulse.ref y.device
  let F ← allocate w.live reserve w.back w.pool m
  let xy ← Press.install ω a F w.k s r α w.len m g
  let p ← Press.fast a w.k s r w.len m g
  let z ← Spoke.issue v a w.e w.ind w.k w.x.m w.φ w.len w.sons Z m p
  let x ← Pulse.fst xy
  let y ← Pulse.snd xy
  let _ ← Pulse.ref z
  Pulse.ref (Clay.Gift.mk x y z)

theorem imprint_ok (a : Axis U) (v : Axis V) (ω : Axis W) (w : Clay.Sheet V U W K)
    (reserve : U → W) (Z : V → Spoke.Cell V K) (y : Clay.Trial U K)
    (h : reserve = w.live) : imprint a v ω w reserve Z y = Clay.imprint a v ω w Z y := by
  subst reserve
  rfl

/-- At entry, the first of two identical copies of `w.k` in `Clay.accept`
is used to load the reserved bank. The bank is consumed once. -/
def accept (a : Axis U) (v : Axis V) (ω : Axis W) (solver : Heavy.Solver U K)
    (p : Prepared V U W K) (D : List (W → K)) (Z : V → Spoke.Cell V K) := do
  let w := p.sheet
  let reserve ← Pulse.ref p.reserve
  let _ ← Pulse.ref w.e
  let _ ← Pulse.ref w.ind
  let _ ← Pulse.ref w.k
  let _ ← Pulse.ref w.b
  let _ ← Pulse.ref w.x
  let _ ← Pulse.ref w.x.m
  let _ ← Pulse.ref w.x.q
  let _ ← Pulse.ref w.φ
  let _ ← Pulse.ref w.len
  let _ ← Pulse.ref w.sons
  let _ ← Pulse.ref w.side
  let _ ← Pulse.ref w.pool
  let _ ← Pulse.ref w.live
  let _ ← Pulse.ref w.back
  let y ← Clay.consult a v w solver Z D
  imprint a v ω w reserve Z y

theorem accept_ok (a : Axis U) (v : Axis V) (ω : Axis W) (solver : Heavy.Solver U K)
    (w : Clay.Sheet V U W K) (D : List (W → K)) (Z : V → Spoke.Cell V K) :
    accept a v ω solver (initial w) D Z = Clay.accept a v ω solver w D Z := rfl

/-- Route output, original clock, and a single consumption by the
recipient for any intervening read-only processing of the sheet. -/
theorem routed (v : Axis V) (ω : Axis W) (a : Axis U) (d : Depot.Grid V W)
    (C : Finset V) (h : V) (x : Arbor.Bed V K) (φ : V → K) (L : ℤ)
    (e : U → V) (z : U) (l : List V) (j : V) (g : ℕ) :
    let r := route v ω a d C h x φ L e z l j g
    let t := Slate.route v ω a d C h x φ L e z l j g
    r.value.sheet = t.val ∧ r.cost = t.time ∧
    ∀ solver D Z, accept a v ω solver r.value D Z = Clay.accept a v ω solver t.val D Z := by
  obtain ⟨u,y⟩ := route_ok v ω a d C h x φ L e z l j g
  dsimp only
  rw [u]
  exact ⟨rfl,y,fun _ _ _ => accept_ok ..⟩

end Archive

end
end FastLDMI.PressAudit
