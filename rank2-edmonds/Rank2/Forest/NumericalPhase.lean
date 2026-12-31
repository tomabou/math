import Rank2.Forest.NumericalGap
import Rank2.Meso.Phase

/-! The phase for arbitrary numbers of compressed left and right
terminals. It starts from the empty forest and the zero probe. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Numerical
open Internal Space Meso Meso.Delay Code Run Circuit Loop Pencil Transfer
open scoped Classical

variable {m n p c u h d w b i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {g : Gauge K} {z : Fin d → K} {x y : Fin m → K}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}
    {a : Data n p m K} {s : Support m} {Y : Memory m p}


def prepare (d m n p : ℕ) : Code (InputW d m n p) (Seed d m n p) :=
  .pair .fst (.pair (.seq .snd .fst)
    (.pair (.seq .snd .snd) (.matrix fun _ _ => .lit false)))

theorem prepared (g : Gauge K) (z : Fin d → K) (x : Fin m → K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K) :
    Meets ((prepare d m n p).run (height g) (z,x,L,C,R))
      (seed z x L C R 0) (p*5) 2 := by
  let ξ : InputW d m n p K := (z,x,L,C,R)
  have ha : Ref g (.fst : Code (InputW d m n p) _) ξ z := ⟨rfl,le_rfl,le_rfl⟩
  have hb : Ref g (.seq .snd .fst : Code (InputW d m n p) _) ξ x := ⟨rfl,le_rfl,le_rfl⟩
  have hc : Ref g (.seq .snd .snd : Code (InputW d m n p) _) ξ (L,C,R) := ⟨rfl,le_rfl,le_rfl⟩
  have hd : Delivers g (fun _ _ => .lit false) ξ (0 : Probe p K) 1 2 := Delivers.zero
  exact (pair_meets ha.meets (pair_meets hb.meets (pair_meets hc.meets hd.pack))).weaken
    (by simp [matCost]) (by decide)

def phase (T : Assets f d m p) (j : Design m n p) : Meso.Phase d n p m :=
  .keep (prepare d m n p)
    (openFirst (Memory.empty m p) T j _ _ (.seq .snd .fst) (recover d m n p))

def duration (b : ℕ) (j : Design m n p) (T : Assets f d m p) :=
  p*5 + fee b j T (Memory.empty m p) none

def phaseH (f : Rates) (j : Design m n p) (c d h : ℕ) :=
  max 2 (wholeH f j d c (h+c) (denseH (4*width m) (h+c+2)))

theorem fee_le (b : ℕ) (j : Design m n p) (T : Assets f d m p) (Y : Memory m p)
    (r : Option (Memory m p)) : fee b j T Y r ≤ fee b j T Y none := by
  cases r with
  | none => exact le_rfl
  | some Z =>
    have hh := j.terms.bound
    simp only [fee,quota,win,static]
    have he : drop Y Z ≤ Y.potential := Nat.sub_le ..
    gcongr

theorem run_ok (hp : Costs b j T)
    (hz : Stage.Alphabet g c z) (ha : InputBound g c a) (hx : Stage.Bounded g h x)
    (hs : State a s x i L C R) :
    Runs g (phase T j) (z,x,L,C,R)
      (Result i (j.gap-1) g (h+c+c+3) a s) (duration b j T) (phaseH f j c d h) := by
  have hc : c ≤ h+c+2 := by omega
  have hw : InputBound g (h+c+2) a :=
    ⟨ha.1.mono hc,ha.2.1.mono hc,ha.2.2.mono hc⟩
  have hd := dense hs hw (hx.mono (by omega)) (by omega) j
  have he := begin_ok hp hz (hx.mono (Nat.le_add_right h c)) (Nat.le_add_left ..)
    ((Nat.le_add_right ..).trans (dense_high ..)) hd
    (Memory.empty_compatible _ _ _) (Memory.empty_bound g c)
  unfold phase duration phaseH
  refine Runs.after (prepared ..) ((Flows.finish (b := 0) he ?_).weaken le_rfl
    (max_eq_left (Nat.zero_le _)).le)
  rintro r W w ⟨hy,hw⟩
  exact ⟨0,hw.trans (fee_le ..),recovered hs hy⟩

theorem phase_ok {Q : Polynomial ℕ}
    (hp : Costs b j T) (hq : ∀ c h, phaseH f j c d h ≤ Q.eval (c+d+m+h)) :
    PhaseOK (phase T j) (j.gap-1) (duration b j T) Q := by
  intro K _ _ g c h z a s x i L C R hz ha hx hs
  obtain ⟨y,hy,hb,hf⟩ := run_ok hp hz ha hx hs
  exact ⟨y,hy.weaken le_rfl (hq ..),hb.mono (by omega),hf⟩

end Rank2.Forest.Epoch.Numerical

