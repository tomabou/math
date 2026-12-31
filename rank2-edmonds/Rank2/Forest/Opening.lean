import Rank2.Forest.Loop

/-! Begin the first interval from any compatible chart. The
preliminary rebuild also handles the newly nonzero rows of a
restriction that has just been enlarged. -/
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


abbrev Seed (d m n p : ℕ) :=
  Both (Point d) (Both (Point m) (Both (Tables n p m) (Mat (Fin p) Unit)))

def seed (z : Fin d → K) (x : Fin m → K) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) : Seed d m n p K :=
  (z,x,(L,C,R),v)

def init (d m n p : ℕ) : Code (Seed d m n p) (Rebuild.Input d m p) :=
  let A : Code (Seed d m n p) (Tables n p m) := .seq (.seq .snd .snd) .fst
  let v := Code.seq (A := Seed d m n p) (.seq .snd .snd) .snd
  .pair .fst (.pair (.seq .snd .fst)
    (.pair (.seq (.seq A .snd) .fst) (.pair (.seq (.seq A .snd) .snd) (.pair v v))))

def select (d m n p : ℕ) :
    Code (Both (Seed d m n p) (Expansion.Columns m p)) (Start.Input d m n p) :=
  .pair (.seq .fst .fst) (.pair (.seq .fst (.seq .snd .fst))
    (.pair (.seq .fst (.seq (.seq .snd .snd) .fst)) .snd))

def openFirst (Y : Memory m p) (T : Assets f d m p) (j : Design m n p) :
    Flow (Seed d m n p) (End (m := m) (p := p) n) :=
  (Flow.after (init d m n p) (Rebuild.boundary T.wake (Journal.empty Y))).retain.bind
    fun B => .after (select d m n p) (begin T j B)

def openH (f : Rates) (j : Design m n p) (d c u h : ℕ) :=
  max (Link.replaceH f m p c h) (peak f j d c u h)

def fee (b : ℕ) (j : Design m n p) (T : Assets f d m p)
    (Y : Memory m p) (r : Option (Memory m p)) :=
  Link.replaceW T + (j.block*unit b j + quota b j Y r)

def Due (b : ℕ) (j : Design m n p) (T : Assets f d m p) (g : Gauge K) (c u : ℕ)
    (Y : Memory m p) (x : Fin m → K) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (r : Option (Memory m p)) (a : End n r K)
    (w : ℕ) :=
  Final j g c u Y x L C R r a ∧ w ≤ fee b j T Y r

omit [DecidableEq K] in
theorem initial {B : Berth m p} {t : Expansion.Columns m p K} {a : End n r K}
    (ht : B.Paid (Journal.empty Y) g c C R t) (hw : w ≤ Link.replaceW T)
    (ha : Goal b j g c u (.reset B) x L C R r a i) :
    Due b j T g c u Y x L C R r a (w+i) := by
  have hf := ha.1.earlier (Quiet.self ..) (fun _ => le_max_right ..) ht.inside ht.decreases
  have hq := quota_next ht.decreases ha.1.decreases b j
  have hm := (Nat.le_add_left ..).trans hq
  exact ⟨hf,Nat.add_le_add hw (ha.2.trans (Nat.add_le_add_left hm _))⟩

theorem opened (hp : Costs b j T)
    (hc : Profile g c u h z x L C R) (hq : Roof g u h x L C R)
    (hy : Y.Compatible C R v) (hv : Small g (Y.allowance c) v) :
    Flows g (openFirst Y T j) (seed z x L C R v) (Due b j T g c u Y x L C R)
      (openH f j d c u h) := by
  have hh : Ref g (init d m n p) (seed z x L C R v)
      (Rebuild.input z x C R v v) := ⟨rfl,le_rfl,le_rfl⟩
  have he := Rebuild.boundary_ok T.awake j.right hc.cover hc.alphabet
    (hc.point.mono hc.bound) hc.dense.core hc.dense.right hv
    (hv.mono ((Y.allowance_le _).trans hc.cover)) hy (Journal.empty_valid ..)
  unfold openFirst
  refine Flows.bind (hh.enter he).retain ?_
  rintro B ⟨a,t⟩ w ⟨⟨ha,ht⟩,hw⟩
  change a = seed z x L C R v at ha
  subst a
  have hu : Ref g (select d m n p) (seed z x L C R v,t)
      (Start.input z x L C R t.1) := by
    have hx : Ref g (select d m n p) (seed z x L C R v,t) (z,x,(L,C,R),t) :=
      ⟨rfl,le_rfl,le_rfl⟩
    exact (congrArg (fun w => Ref g (select d m n p) (seed z x L C R v,t)
      (z,x,(L,C,R),w)) ht.current.1).mp hx
  exact (hu.route (began hp hc ht.safe hq)).change fun _ _ _ h => initial ht hw h


def ceiling (m c u h : ℕ) := h + rawH m c u h

def wholeH (f : Rates) (j : Design m n p) (d c u h : ℕ) :=
  openH f j d c u (ceiling m c u h)

theorem begin_ok (hp : Costs b j T)
    (hz : Stage.Alphabet g c z) (hx : Stage.Bounded g u x)
    (h₁ : c ≤ u) (h₂ : u ≤ h) (hd : Dense g h L C R)
    (hy : Y.Compatible C R v) (hv : Small g (Y.allowance c) v) :
    Flows g (openFirst Y T j) (seed z x L C R v) (Due b j T g c u Y x L C R)
      (wholeH f j d c u h) := by
  have hw := start_roof j hd (hx.mono h₂) u c
  have hu : h ≤ ceiling m c u h := Nat.le_add_right ..
  have hh : rawH m c u h ≤ ceiling m c u h := Nat.le_add_left ..
  exact opened (h := ceiling m c u h) hp
    ⟨hz,hx,hd.mono hu,h₁,h₂.trans hu,(Nat.le_add_right ..).trans hh⟩
    (fun _ _ _ _ hq hb => (hw _ _ _ _ hq hb).mono hh) hy hv

end Rank2.Forest.Epoch.Loop

