import Rank2.Forest.Orbit

/-! Well-founded execution by a bounded number of discrete passes.
The global potential decreases before the only recursive call. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Loop
open Internal Space Meso Meso.Delay Code Run Circuit
open scoped Classical

variable {m n p c u h d w b i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x : Fin m → K}
    {f : Rates} {j : Design m n p} {s : Lane m p} {l : Spool s n K}
    {t : Scene m p} {T : Assets f d m p}
    {e : Departure s} {o : Visit s.Y} {y : Fin m → K}
    {Y Z : Memory m p} {r : Option (Memory m p)}


def round (T : Assets f d m p) (j : Design m n p) (next : Tail d n m p) :
    Tail d n m p
  | .run s => pass s T j next
  | .reset B => welcome B T j next

def run (T : Assets f d m p) (j : Design m n p) : ℕ → Tail d n m p
  | 0 => fun _ => .fail
  | N+1 => round T j (run T j N)

theorem certified (hp : Costs b j T) (g : Gauge K) (c u h : ℕ) (z : Fin d → K) (N : ℕ) :
    Certified b j f g c u h z N (run T j N) := by
  induction N with
  | zero =>
    intro t a x L C R hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ N ih =>
    intro t a x L C R hn hq hr
    cases t with
    | run s =>
      obtain ⟨v,l,hs,rfl⟩ := hr
      exact passed hp hs hq (Nat.le_of_lt_succ hn) ih
    | reset B =>
      obtain ⟨hc,v,hv,rfl⟩ := hr
      exact welcomed hp hc hv hq (Nat.le_of_lt_succ hn) ih

def begin (T : Assets f d m p) (j : Design m n p) (B : Berth m p) :
    Flow (Start.Input d m n p) (End (m := m) (p := p) n) :=
  run T j (B.state.potential+1) (.reset B)

theorem began {B : Berth m p} (hp : Costs b j T)
    (hc : Profile g c u h z x L C R) (hv : B.Safe g c C R v) (hq : Roof g u h x L C R) :
    Flows g (begin T j B) (Start.input z x L C R v)
      (Goal b j g c u (.reset B) x L C R) (peak f j d c u h) :=
  certified hp g c u h z _ (t := .reset B) (Nat.lt_succ_self _) hq ⟨hc,v,hv,rfl⟩

end Rank2.Forest.Epoch.Loop

