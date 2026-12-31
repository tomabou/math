import Rank2.Device.Interface
import Rank2.OnlineOverall.Range
import Rank2.OnlineMeso.Ready
import Rank2.OnlinePhase.Certified
import Rank2.OnlineLoop.Final

/-! Fixed inputs of the three phase compilers. All configuration tables
are integral. The dimension-dependent designs in Low and Track occur only
under Guard, with their correspondence to the finite tables in Prop. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.Device.Phase
open Online Forest Forest.Epoch OnlineOverall OnlineSchedule
open OnlineMeso (Pivot SmallKit MediumKit HighKit)
variable {l c t a b q : ℕ} {X : Type} {α β γ : ℝ}

structure Low where
  chips : Hardware
  L : ℕ
  layout : Guard Layout
  ready : ShortPlaced layout.spec chips L

structure Track (α β γ : ℝ) where
  chips : Hardware
  L : ℕ
  layout : Guard (OnlineOverall.Schedule α γ)
  ready : BandPlaced layout.spec chips β L

structure Local (X : Type) where
  stock : X
  low : Low

structure Start (X : Type) extends Local X where
  pivot : Pivot

structure Finish (X : Type) extends Start X where
  high : Track (17/25) (91/100) (18/25)
  medium : Track (49/100) (41/50) (17/25)
  B : ℕ

/-- Use the same concrete traversal for every shape. -/
def allowance (c t : ℕ) := OnlineLoop.scale (OnlineLoop.factor c t) + 2048

@[noinline,nospecialize] def equipment (r : Resources) :
    Equipment r.l r.c r.t r.a r.b (allowance (multiplier r.c r.t r.a r.b) (r.t+r.b)) :=
  ⟨r.f,r.run,OnlinePhase.evaluate
    (OnlineLoop.build UniformForest.Interior.settlement _ _)⟩

variable (e : Equipment l c t a b q)

def short (s : Low) : SmallKit :=
  ⟨l,q+1,Guard.wrap (e.short s.layout.spec),by
    rw [Guard.spec_wrap]
    exact e.shortRun s.chips s.layout s.ready⟩

def station (s : Low) : Station :=
  ⟨Guard.wrap (e.serve s.layout.spec),l,q+1,by
    rw [Guard.spec_wrap]
    exact e.serveRun s.chips s.layout s.ready⟩

@[macro_inline] def route (u : Track α β γ) (v : Pair β γ) :
    OnlineMeso.BandEC (e.band u.layout.spec) l (q+1) α γ := by
  have work (g : Guard ℝ) (d : Guard (ℝ × ℝ)) (h : Track g.spec d.spec.1 d.spec.2)
      (p : Pair d.spec.1 d.spec.2) :
      OnlineMeso.BandEC (e.band h.layout.spec) l (q+1) g.spec d.spec.2 :=
    e.bandRun g d p h.chips h.layout h.ready
  have w := work (Guard.wrap α) (Guard.wrap (β,γ))
  rw [Guard.spec_wrap,Guard.spec_wrap] at w
  exact w u v

def high (s : Track (17/25) (91/100) (18/25)) : HighKit :=
  ⟨l,q+1,Guard.wrap (e.band s.layout.spec),by
    rw [Guard.spec_wrap]
    exact route e s tall⟩

def medium (s : Track (49/100) (41/50) (17/25)) : MediumKit :=
  ⟨l,q+1,Guard.wrap (e.band s.layout.spec),by
    rw [Guard.spec_wrap]
    exact route e s mid⟩

def warm (p : Pivot) (s : SmallKit) : Trial :=
  ⟨Guard.wrap (OnlineMeso.priced (p.initial s)),OnlineMeso.Reset.price s.c+32,39,by
    rw [Guard.spec_wrap]
    exact p.warmRun s⟩

def bands (p : Pivot) (h : HighKit) (m : MediumKit) (s : SmallKit) (B : ℕ) : Routine :=
  ⟨Guard.wrap (p.system h m s B),
    2*max (max (OnlineMeso.Reset.price h.c+38) (OnlineMeso.Reset.price m.c+38)) (OnlineMeso.Reset.price s.c+32),
    181,by
      rw [Guard.spec_wrap]
      exact p.middleRun h m s B⟩

variable (mk : X → Resources)

def start (u : Start X) : Trial :=
  warm u.pivot (short (equipment (mk u.stock)) u.low)

def localRun (u : Local X) : Station :=
  station (equipment (mk u.stock)) u.low

def finish (u : Finish X) : Routine :=
  let r := equipment (mk u.stock)
  bands u.pivot (high r u.high) (medium r u.medium) (short r u.low) u.B

end Rank2.Device.Phase
