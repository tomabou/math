import Rank2.OnlineLoop.Move

/-! The survey used by a live lane. The register wire is supplied by
the physical layout. The hidden logical survey only indexes the typed
approximations and is never expanded by the evaluator. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}
open OnlineSchedule OnlineAssets
variable {s : Lane m p} {N : ℕ} {A : Wire}

open Movement

abbrev Observes (a : Survey A d m n p) (c t N : ℕ) :=
  Protect.Files a.lane → Program a.X c t → Blueprint a.f a.j c t →
  Inspect.Files a.files c 16 → OnlineDelay.Access a.handler c t →
  Inspect.Background a.lane → Inspect.Keys a.lane.I →
  Inspect.LookupFresh a.files a.j c 144 →
  Enough m 16 t 144 c N →
  FF' (Outcome.pass a.j a.X a.files a.handler) Decision.view N (passFee m t 16)

@[macro_inline] def play (a : Survey A d m n p) : Observes a c t N :=
  Guard.call (P:=fun a : Survey A d m n p => Observes a c t N)
    (fun h => Movement.play h) a

@[macro_inline] def access (y : Resident s) (z : Blueprint f j c t) (hi : s.delay ≤ j.block) :
    OnlineDelay.Access (f.device j s.delay hi) c t := by
  have hb : y.depth ≤ j.block := y.held.le.trans hi
  have he : ∀ k, k = s.delay → ∀ h : k ≤ j.block, OnlineDelay.Access (f.device j k h) c t = OnlineDelay.Access (f.device j s.delay hi) c t := by
    rintro k rfl _
    rfl
  exact Eq.mp (he _ y.held hb)
    (z.access y.depth hb)

abbrev AtWire (g : Guest m p) (T : Assets f d m p) (j : Design m n p)
    (hi : g.lane.spec.delay ≤ j.block) (c t N : ℕ) (A : Wire) :=
  ∀ r : Guard (Registers A g.lane.spec d n), Inspect.Files r.spec c 16 →
    FF' (Outcome.pass j T r.spec (f.device j _ hi)) Decision.view N (passFee m t 16)

@[noinline,nospecialize] def actualFresh
    (j : Guard (Design m n p)) (g : Guest m p)
    (A : Wire) (r : Guard (Registers A g.lane.spec d n))
    (x : Inspect.Files r.spec c 16) (hc : 160 ≤ c) : Inspect.LookupFresh r.spec j.spec c 144 :=
  let v := g.card
  OnlineCache.fresh v.files.known.layout (background g) v.ready.cover x hc

@[noinline,nospecialize] def actualAccess
    (f : Guard Rates) (j : Guard (Design m n p))
    (g : Guest m p) (z : Blueprint f.spec j.spec c t) (hi : g.lane.spec.delay ≤ j.spec.block) :
    OnlineDelay.Access (f.spec.device j.spec _ hi) c t :=
  access g.card z hi

@[noinline,nospecialize] def direct
    (f : Guard Rates) (T : Guard (Assets f.spec d m p)) (j : Guard (Design m n p))
    (g : Guest m p) (u : Program T.spec c t)
    (z : Blueprint f.spec j.spec c t) (hi : g.lane.spec.delay ≤ j.spec.block)
    (hN : Enough m 16 t 144 c N) (A : Wire)
    (r : Guard (Registers A g.lane.spec d n))
    (x : Inspect.Files r.spec c 16) (v : OnlineDelay.Access (f.spec.device j.spec _ hi) c t)
    (w : Inspect.LookupFresh r.spec j.spec c 144) :
    FF' (Outcome.pass j.spec T.spec r.spec (f.spec.device j.spec _ hi))
      Decision.view N (passFee m t 16) :=
  play (A:=A) ⟨f.spec,j.spec,T.spec,g.lane.spec,r.spec,f.spec.device j.spec _ hi⟩
    g.card.files u z x v (background g) (knownKeys g) w hN

@[noinline,nospecialize] def inspect
    (f : Guard Rates) (T : Guard (Assets f.spec d m p)) (j : Guard (Design m n p))
    (g : Guest m p) (u : Program T.spec c t)
    (z : Blueprint f.spec j.spec c t) (hi : g.lane.spec.delay ≤ j.spec.block)
    (hc : 160 ≤ c) (hN : Enough m 16 t 144 c N) (A : Wire) :
    AtWire g T.spec j.spec hi c t N A :=
  fun r x => direct f T j g u z hi hN A r x (actualAccess f j g z hi)
    (actualFresh j g A r x hc)

@[noinline,nospecialize] def observe
    (f : Guard Rates) (T : Guard (Assets f.spec d m p)) (j : Guard (Design m n p))
    (g : Guest m p) (u : Program T.spec c t)
    (z : Blueprint f.spec j.spec c t) (hi : g.lane.spec.delay ≤ j.spec.block)
    (hc : 160 ≤ c) (hN : Enough m 16 t 144 c N) :
    FF' (Outcome.pass j.spec T.spec (Registers.access g.lane.spec d n) (f.spec.device j.spec _ hi))
      Decision.view N (passFee m t 16) :=
  let e := Eq.mp (congrArg (AtWire g T.spec j.spec hi c t N) (laneWire_eq d n g))
    (inspect f T j g u z hi hc hN (laneWire d n g))
  Guard.call (P:=fun r => Inspect.Files r c 16 →
    FF' (Outcome.pass j.spec T.spec r (f.spec.device j.spec _ hi)) Decision.view N (passFee m t 16))
    e (Registers.access g.lane.spec d n) (registers d n c g)

end Rank2.OnlineLoop
