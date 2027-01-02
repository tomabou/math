import NR15.Spine.Fund

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spine


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {S Z : Type} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs}

variable {I : Type*} {r : Loop F S Z} {v : I → Stage F}
  {a : I → S} {b : I → Z} {T : I → ℝ} {Q : I → ℕ}

theorem packet (h : Paced F (fun i => Engine.packet (v i) (a i)) b T Q) :
    Paced F (fun i => Engine.packet (v i) (a i))
      (fun i => Engine.packet (v i) (b i)) T Q :=
  (Paced.input.fst.fst.pair h).pair Paced.input.snd

theorem raise (h : Paced F a b (fun i => budget δ d 0 0 (v i)) (fun i => (v i).limit q))
    (f : Stage F → ℕ) (n : ℕ) (u : d ≤ k) (w : q ≤ j) :
    Paced F a b (fun i => budget δ k n (f (v i)) (v i)) (fun i => (v i).limit j) :=
  (h.mono (fun _ => budget_le _ u _ _)).cap
    (fun _ => Nat.pow_le_pow_right (logFactor_pos _) w)

variable (p : Port.Entries F δ) (e : r.Funded δ d n q)

def middle (i : Engine.Begin F n) : Begin F n :=
  ⟨i.t,i.t.read i.x,p.start i.t i.x,prep p i.good⟩

include e in
theorem first :
    Paced F (fun i : Engine.Begin F n => Engine.src i.t i.x)
      (fun i => r.pack (r.start i.t (p.start i.t i.x)))
      (fun i => budget δ (p.d+d) n (r.factor i.t) i.t)
      (fun i => i.t.limit (p.q+q)) := by
  have w := p.kickoff.pull (fun i : Engine.Begin F n =>
    (⟨i.t,i.x,i.good.trimmed⟩ : Engine.First F))
  have y := e.kickoff.pull (middle p)
  exact (packet (v:=Engine.Begin.t) (a:=fun i => Digit.bare i.x)
    (raise w r.factor n (Nat.le_add_right ..) (Nat.le_add_right ..))).seq
    (raise y r.factor n (Nat.le_add_left ..) (Nat.le_add_left ..))

def job (i : Engine.Job (r.via p)) : r.Job := ⟨i.t,i.s,i.good⟩
def final (i : Engine.Final (r.via p)) : r.Final := ⟨job p i.toJob,i.done⟩

include e in
theorem exited (i : Engine.Final (r.via p)) :
    ∃ W S₀, Port.Ready i.t W S₀ (r.finish i.t i.s) := by
  obtain ⟨W,S₀,_,b,_⟩ := e.ends i.t i.s i.good i.done
  exact ⟨W,S₀,b⟩

def last (e : r.Funded δ d n q) (i : Engine.Final (r.via p)) : Port.Last F :=
  ⟨i.t,_,_,_,(exited p e i).choose_spec.choose_spec⟩

include e in
theorem paid :
    Engine.PaidSteps (r.via p) δ (p.d+d) n (p.q+q) where
  toRuns := run p e.toWorks
  openPaid := first p e
  stepPaid := ((e.advance.pull (job p)).mono
    (fun _ => fee_le _ (Nat.le_add_left ..) _)).cap
    (fun _ => Nat.pow_le_pow_right (logFactor_pos _) (Nat.le_add_left ..))
  closePaid := by
    have w := e.landing.pull (final p)
    have y := p.landing.pull (last p e)
    exact (packet (v:=fun i : Engine.Final (r.via p) => i.t)
      (a:=fun i => r.pack i.s)
      (raise w r.factor n (Nat.le_add_left ..) (Nat.le_add_left ..))).seq
      (raise y r.factor n (Nat.le_add_right ..) (Nat.le_add_right ..))


end NR15.Spine
