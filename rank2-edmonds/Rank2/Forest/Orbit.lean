import Rank2.Forest.Decide

/-! One entire pass, starting either at live registers or at a
dense boundary. The entry consumes the credit saved for it. -/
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


variable {N : ℕ} {next : Tail d n m p} {B : Berth m p}

def pass (s : Lane m p) (T : Assets f d m p) (j : Design m n p) (next : Tail d n m p) :
    Flow (s.wire d n) (End (m := m) (p := p) n) :=
  if hb : s.delay ≤ j.block then
    let k := Registers.access s d n
    (Outcome.pass j T k (f.device j _ hb)).retain.bind (decideNext k T j hb next)
  else .fail

theorem passed (hp : Costs b j T)
    (hc : Sitting f j s g c u h z x L C R v l) (hq : Roof g u h x L C R)
    (hn : s.Y.potential ≤ N) (hs : Certified b j f g c u h z N next) :
    Flows g (pass s T j next) (pack s z x L C R v l)
      (Goal b j g c u (.run s) x L C R) (peak f j d c u h) := by
  rw [pass,dite_eq_left hc.length]
  have hw := Watching.watch hc hc.length
  have hi : Outcome.peak f j c u d h ≤ peak f j d c u h :=
    le_trans (le_max_right ..) (le_max_left ..)
  refine Flows.bind_same (Flows.weaken ((Outcome.passed T hw).save (Ref.arg ..).meets) hi) ?_
  rintro i ⟨a,W⟩ k ⟨ha,ht⟩
  change a = pack s z x L C R v l at ha
  subst a
  exact decided hp hw.view hc hq hc.length hn hs ht

omit [DecidableEq K] in
theorem start_credit {a : End n r K} (hw : w ≤ j.block*unit b j)
    (hz : s.spent = 0) (hd : s.Y.potential = B.state.potential)
    (ha : s.Y.forest.active = B.state.forest.active)
    (hi : Goal b j g c u (.run s) x L C R r a i) :
    Goal b j g c u (.reset B) x L C R r a (w+i) := by
  have he : Inside B.state.forest.active s.Y.forest.active := fun _ h => by rwa [ha]
  have ho : i ≤ quota b j B.state r := by
    have hx : i ≤ 2*s.spent*unit b j + quota b j s.Y r := hi.2
    rw [hz,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,quota_same b j hd r] at hx
    exact hx
  exact ⟨hi.1.earlier (Quiet.self ..) (fun _ => le_max_right ..) he hd.le,
    Nat.add_le_add hw ho⟩

def welcome (B : Berth m p) (T : Assets f d m p) (j : Design m n p) (next : Tail d n m p) :
    Flow (Start.Input d m n p) (End (m := m) (p := p) n) :=
  (Start.enter T.hd n B).bind fun
    | none => .send none .arg
    | some s => pass s T j next

theorem welcomed (hp : Costs b j T)
    (hc : Profile g c u h z x L C R) (hv : B.Safe g c C R v) (hq : Roof g u h x L C R)
    (hn : B.state.potential ≤ N) (hs : Certified b j f g c u h z N next) :
    Flows g (welcome B T j next) (Start.input z x L C R v)
      (Goal b j g c u (.reset B) x L C R) (peak f j d c u h) := by
  have ht := f.h_table j h
  have hh := Start.entered (single := j.single) (b := j.block) T.hd j.left hc.alphabet
    hc.point (hc.low.trans ht) (hc.first.trans (hc.bound.trans ht)) (f.originate j h) hv
    (hc.dense.mono ht) (hc.image f j (hv.probe.mono (B.state.allowance_le _)))
  have hi : Start.peak m (f.tableH j h) u c ≤ peak f j d c u h :=
    le_trans (le_max_left ..) (le_max_left ..)
  unfold welcome
  refine Flows.bind_same (Flows.weaken hh hi) ?_
  rintro (_|s) a w ⟨ha,hw⟩
  · obtain ⟨hy,hg⟩ := ha
    exact Flows.send (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩
      ⟨⟨hg,hy⟩,(hw.trans hp.openW).trans (Nat.le_add_right ..)⟩
  obtain ⟨hz,hf,hd,ha,l,hL,rfl⟩ := ha
  have hv' : Sitting f j s g c u h z x L C R v l := ⟨hc,hf,hL⟩
  exact (passed hp hv' hq (hd.le.trans hn) hs).change
    fun _ _ _ h => start_credit (hw.trans hp.openW) hz hd ha h

end Rank2.Forest.Epoch.Loop

