import LDMI.Growth
import LDMI.PathTable

/-! One deterministic search iteration. The left alternative extends
the forest, the right alternative either returns an augmenting mask
or reports exhaustion of contact and growth. -/
open Finset
namespace LDMI
abbrev Scene (V K W : Type*) := State V K W × Mat V W × Wood V
abbrev Tick (V K W : Type*) := Scene V K W ⊕ Option (Finset V)

variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {t : Wood V} {x y i j k h b u v g : V} {z : Site V} {J S P : Finset V}
  {ρ : Mat V W} {base : V} {w : Sweep V}
set_option linter.unusedSectionVars false

def Answer (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V) :
    Option (Finset V) → Prop
  | some P => z = .all ∧ Boost I r P
  | none => Halt I r z t

def Next (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V) :
    Tick V K W → Prop
  | .inl a => Stage I z r t a.1 a.2.2 ∧ Cache I.f a.1 a.2.1
  | .inr ans => Answer I r z t ans

namespace Sweep
variable (w : Sweep V) (base : V) (f : Frame V) (z : Site V)
    (r : State V K W) (ρ : Mat V W) (t : Wood V)

def collide (u v : V) : Tick V K W :=
  let h := w.leader t u v
  let k := w.leader t v u
  let a := t.own h
  if a ∈ t.seen then
    let b := w.fresh base f r.d
    let J := t.both u v
    let m := t.table w f b u v h k
    let R := t.combine r z f J a b
    let T := (Extension.front J b (t.par a) m (t.extended a)).apply t R.d
    .inl (R,growCache ρ r.d (z.sky r) b (f.mate b),T)
  else .inr (some (t.bridge u v h k))

variable [DecidableEq K]

def grow (x y : V) : Scene V K W :=
  if y ∈ z.bare r f then
    let b := w.fresh base f r.d
    let R := r.wrap f (z.sky r) {y,f.mate y} b x y
    (R,growCache ρ r.d (z.sky r) b (f.mate b),(t.sprout f b x y).apply t R.d)
  else
    let b := w.locate r z y
    if tightAt r ρ x b then
      (r.graft b x,ρ,(t.awake b x b false).apply t r.d)
    else
      (r,ρ,(t.awake b x (w.inlet r ρ t b x) true).apply t r.d)

def tick : Tick V K W :=
  match w.contact base r ρ t with
  | some p => w.collide base f z r ρ t p.1 p.2
  | none =>
    match w.growth base f r ρ z t with
    | some p => .inl (w.grow base f z r ρ t p.1 p.2)
    | none => .inr none
end Sweep

namespace Cache
variable (q : Cache I.f r ρ) (f : Forest I r z t) (w : Sweep V) (base : V)
include q f

theorem collide (e : Meet r t u v) : Next I r z t (w.collide base I.f z r ρ t u v) := by
  have p := w.fork f e.toContact
  simp only [Sweep.collide]
  split
  next a =>
    have free := w.free base f
    rw [p.table f a]
    have ins := p.bundle e f a free w
    exact ⟨.wrap ins (p.gather f e.toContact a free).extra,ins.cache q⟩
  next a =>
    obtain ⟨m,n⟩ := p.start.resolve_right (fun g => a g.1)
    exact p.augment e f m n

variable [DecidableEq K]

theorem grow (e : Growth I r z t x y) :
    Next I r z t (.inl (w.grow base I.f z r ρ t x y)) := by
  simp only [Sweep.grow]
  split
  next bare =>
    have p := e.sprout f bare (w.free base f)
    exact ⟨p.stage,p.ins.cache q⟩
  next n =>
    obtain ⟨m,l⟩ := e.locate f w n
    have a := e.awake f m l
    have h := q.tight (f.active_live e.act) (f.bud_live a.cut)
    split
    next g => exact ⟨.graft a (h.mp g),q⟩
    next g => exact ⟨.back a (a.reverse q w l e.edge (mt h.mpr g)),q⟩

theorem tick (run : z.running r) : Next I r z t (w.tick base I.f z r ρ t) := by
  unfold Sweep.tick
  cases a : w.contact base r ρ t with
  | some p => exact q.collide f w base (q.meet f a)
  | none =>
    cases b : w.growth base I.f r ρ z t with
    | some p => exact q.grow f w base (q.growth f b)
    | none =>
      exact (show Halt I r z t from ⟨f,run,q.no_contact f a,q.no_growth f b⟩)

end Cache
end LDMI
