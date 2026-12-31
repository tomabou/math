import Rank2.Forest.Admission

/-! Complete dense entry, including both the immediate gain and the
initialization of an empty deferred correction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Start
open Internal Space Meso Meso.Delay Code Run Circuit

variable {m n p c h t b d u : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {B : Berth m p}
    {single : Bool} {z : Fin d → K} {x : Fin m → K}

def enter (hd : 15 ≤ d) (n : ℕ) (B : Berth m p) :
    Flow (Input d m n p) (Output (m := m) (p := p) d n) :=
  (EntranceLog.openLog B (reader d m n p) (left d m n p)).retain.bind fun r =>
    match r.first with
    | none => .send (some (lane r)) (build d r)
    | some (i,e) => .after .fst (reward hd i e)

def work (m n p : ℕ) :=
  EntranceLog.work m n p + (12*width m + emptyW m n + rewardW m)

def peak (m t u c : ℕ) :=
  max (EntranceLog.peak m t) (rewardH t u c)

theorem entered (hd : 15 ≤ d) (hn : n ≤ 4*width m)
    (hz : Stage.Alphabet g c z) (hx : Stage.Bounded g u x)
    (ht : 2 ≤ t) (hc : c ≤ t) (hh : 4*Forecast.high m t+7 ≤ h)
    (hb : B.Safe g c C R v) (hm : Dense g t L C R) (hv : Small g t (R*v)) :
    Arrives g (enter hd n B) (input z x L C R v)
      (Offered B single g b c t h u z x L C R v) (work m n p) (peak m t u c) := by
  obtain ⟨hq,hl⟩ := read hm hv ht z x
  have he := EntranceLog.opened hb hq hl ht
  unfold enter work peak
  refine Arrives.bind he.retain ?_
  rintro r ⟨a,U⟩ ⟨ha,hr,hU,hs⟩
  change a = input z x L C R v at ha
  subst a
  cases hf : r.first with
  | none =>
    have hw := Forecast.increases m t
    have hr' := hm.right.mono (show t ≤ h by omega)
    obtain ⟨M,hM,hm'⟩ := built r hn hm z x v
    have hu := hs.mono hh
    rw [hU] at hu
    have hh' : U = C*r.home.state.forest.Q C (R*v) := hU
    subst U
    refine Arrives.send (hm'.weaken (Nat.le_add_right ..) (Nat.zero_le _)) ?_
    exact ⟨rfl,fits ..,rfl,rfl,_,valid hr hf hM hr' hu,rfl⟩
  | some j =>
    obtain ⟨i,e⟩ := j
    have hj := hr.result
    rw [hf,Sight.Primary] at hj
    have hs' := rewarded hd hz hx ht hc hq hl (B := B) (i := i) (e := e)
      (b := b) (h := h) (single := single) hj
    have hf' : Ref g (.fst : Code (Seed d m n p) _) (input z x L C R v,U)
        (input z x L C R v) := ⟨rfl,le_rfl,le_rfl⟩
    exact (hf'.enter hs').weaken (Nat.le_add_left ..) le_rfl

end Rank2.Forest.Epoch.Start
