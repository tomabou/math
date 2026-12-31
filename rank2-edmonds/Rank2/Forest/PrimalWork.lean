import Rank2.Forest.PrimalEvaluate
import Rank2.Forest.PrimalGround

/-! Combining compression, exact search with deletions, and recovery of
the point and minor. The alphabet is still a separate argument. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Run Code Pencil Compress Assembly Polynomial

variable {K : Type} [Field K] [DecidableEq K] {n p m d w v t r i j b C G E F G' : ℕ}
    {a : Data n p m K} {g : Gauge K}
    {P Q H : ℕ[X]} {q u : Pass d m} {f : Inspect m}
    {z : Fin d → K} {w' : ℕ} {T : Tools n p m} {pre : Pre n p m}

abbrev Ask (d n p m : ℕ) := Both (Point d) (Data n p m)
abbrev Worker (d n p m : ℕ) := Code (Ask d n p m) (Tuple n p m)

def prepare (full : Bool) (pre : Pre n p m) (q u : Pass d m) (f : Inspect m) :
    Code (Ask d n p m) (Task n p m) :=
  .pair .snd (.seq (.pair .fst (.seq (.seq .snd pre) .snd)) (seek full q u f))

def work (full : Bool) (pre : Pre n p m) (q u : Pass d m) (f : Inspect m) (T : Tools n p m) :
    Worker d n p m := (prepare full pre q u f).seq (finalize T)

def stageH (P Q H : ℕ[X]) (C G G' n p m d b : ℕ) :=
  let l := Grid.preprocessBits C G n p m b
  b + l + seekH P Q H m d G' (b + l)

def workH (P Q H : ℕ[X]) (C G G' E F n p m d b : ℕ) :=
  let h := stageH P Q H C G G' n p m d b
  let N := 2*extent n p m
  h + finalH N (E*N) (F*(4*N)) h

def workW (full : Bool) (n p m t w w' v i j : ℕ) :=
  t + seekW full m w w' v + finalW (2*extent n p m) i j

theorem prepare_ok (full : Bool) (hp : Prepared pre t C G)
    (hq : Stage.Achieves q (2*m) 0 w P) (hu : Stage.Achieves u 2 0 w' Q)
    (hh : Envelopes Q H) (hf : Inspects f v G')
    (ha : InputBound g b a) (hz : Stage.Alphabet g b z) :
    ∃ s x, Meets ((prepare full pre q u f).run (height g) (z,a)) (a,s,x)
      (t + seekW full m w w' v) (stageH P Q H C G G' n p m d b) ∧
      Stage.Bounded g (stageH P Q H C G G' n p m d b) x ∧ Selected full a s x := by
  let l := Grid.preprocessBits C G n p m b
  obtain ⟨B,hpre,hB,hc⟩ := hp K g b a ha
  change B.Small g l at hB
  have hB' : B.Small g (b+l) :=
    ⟨hB.1.mono (by omega),hB.2.1.mono (by omega),hB.2.2.mono (by omega)⟩
  have hz' : Stage.Alphabet g (b+l+5) z := ⟨hz.1,hz.2.mono (by omega)⟩
  obtain ⟨s,x,hq',hx,hs⟩ := seek_ok full hq hu hh hf hB' hz' hc
  have hv : Meets ((.snd : Code (Ask d n p m) _).run (height g) (z,a)) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have he : Meets ((.fst : Code (Ask d n p m) _).run (height g) (z,a)) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hr : Meets ((.snd : Code (Both Index (Buf m)) _).run (height g)
      ((base a).rank,B.buf)) B.buf 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hw := pair_meets hv (seq_meets (pair_meets he (seq_meets (seq_meets hv hpre) hr)) hq')
  refine ⟨s,x,hw.weaken (by omega) ?_,hx.mono ?_,hs⟩
  · change max 0 (max (max 0 (max (max 0 l) 0)) _) ≤ b+l+seekH P Q H m d G' (b+l)
    omega
  · exact Nat.le_add_left .. 

def Does (R : ResultLaw) (q : Worker d n p m) (w : ℕ) (F : ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ)
    (z : Fin d → K) (a : Data n p m K), Stage.Alphabet g b z → InputBound g b a →
    ∃ (y : Report n p m) (x : Fin m → K),
      Meets (q.run (height g) (z,a)) (y,x) w (F b) ∧ R.realizes a y x

def Strong (R : ResultLaw) (q : Worker d n p m) (w : ℕ) (F : ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ)
    (z : Fin d → K) (a : Data n p m K), Stage.Alphabet g b z → InputBound g b a →
    ∃ (y : Report n p m) (x : Fin m → K),
      Meets (q.run (height g) (z,a)) (y,x) w (F b) ∧ R.realizes a y x ∧ Stage.Bounded g (F b) x

theorem Strong.weak {R : ResultLaw} {q : Worker d n p m} {F : ℕ → ℕ}
    (hq : Strong R q w F) : Does R q w F := by
  intro K _ _ g b z a hz ha
  obtain ⟨y,x,ht,hr,_⟩ := hq K g b z a hz ha
  exact ⟨y,x,ht,hr⟩

def Tools.Fits (T : Tools n p m) (i j E F : ℕ) :=
  let N := 2*extent n p m
  Ready T N i j (E*N) (F*(4*N))

theorem work_ok (full : Bool) (hp : Prepared pre t C G)
    (hq : Stage.Achieves q (2*m) 0 w P) (hu : Stage.Achieves u 2 0 w' Q)
    (hh : Envelopes Q H) (hf : Inspects f v G') (hT : T.Fits i j E F) :
    Strong (law full) (work full pre q u f T) (workW full n p m t w w' v i j)
      (workH P Q H C G G' E F n p m d) := by
  intro K _ _ g b z a hz ha
  obtain ⟨s,x,hw,hx,hs⟩ := prepare_ok full hp hq hu hh hf ha hz
  have hb : b ≤ stageH P Q H C G G' n p m d b := by unfold stageH; dsimp; omega
  have ha' : InputBound g (stageH P Q H C G G' n p m d b) a :=
    ⟨ha.1.mono hb,ha.2.1.mono hb,ha.2.2.mono hb⟩
  obtain ⟨y,hy,hr⟩ := finalize_ok ha' hx hT hs
  exact ⟨y,x,(seq_meets hw hy).weaken le_rfl (max_le (Nat.le_add_right ..)
    (Nat.le_add_left ..)),hr,hx.mono (Nat.le_add_right ..)⟩

end Rank2.Primal

