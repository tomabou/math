import Rank2.Assembly.Launch

/-! Compiling away the extension, restoring the rank shift, and proving
the two postconditions on the original input. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Assembly
open Matrix Run Pencil Compress

variable {K L : Type} [Field K] [Field L] {n p m d w v i j k b h C G : ℕ}
    {a : Data n p m K} {B : Basic m K} {s : Support m} {g : Gauge K}
open Extension Recovery Polynomial
attribute [local irreducible] Pencil.rank
variable [DecidableEq K] {P Q H : ℕ[X]} {q u : Pass d m} {f : Inspect m}
    {z : Fin d → K} {w' : ℕ} {full : Bool}
variable {D G' t : ℕ} {r : Standalone m} {pre : Pre n p m}

def unitW (full : Bool) (D d m w w' v : ℕ) :=
  Extension.overhead m d + factor D d * answerW full m w w' v
def unitH (P Q H : ℕ[X]) (m d G b : ℕ) :=
  alphaH d + answerH P Q H m d G (b+alphaH d)

theorem unit_ok (hq : Stage.Achieves q (2*m) 0 w P) (hu : Stage.Achieves u 2 0 w' Q)
    (hh : Envelopes Q H) (hf : Inspects f v G)
    (hr : Simulated (answer full q u f) r D) (hB : B.Small g b) :
    ∃ y, Meets (r.run (height g) B.buf) y (unitW full D d m w w' v)
        (unitH P Q H m d G b) ∧ Keeps full B y := by
  obtain ⟨L,_,_,e,g',z,he,hz,hw⟩ := hr K g B
  have hB' : (B.map e).Small g' (b+alphaH d) := by
    refine ⟨fun i j => ?_,fun i j => ?_,fun i j => ?_⟩
    · exact (he _).trans ((hB.1 i j).trans (Nat.le_add_right ..))
    · exact (he _).trans ((hB.2.1 i j).trans (Nat.le_add_right ..))
    · exact (he _).trans ((hB.2.2 i j).trans (Nat.le_add_right ..))
  obtain ⟨y,hy,hk⟩ := answer_ok hq hu hh hf hB' ⟨hz.1,hz.2.mono (by omega)⟩ full
  dsimp only at hw
  rw [hy.1] at hw
  refine ⟨y,hw.weaken (Nat.add_le_add_left (Nat.mul_le_mul_left _ hy.2.1) _) ?_,descend hk⟩
  exact max_le (Nat.le_add_right ..) (hy.2.2.trans (Nat.le_add_left ..))

def reset (m : ℕ) : Code (Both Index (Reply m)) (Reply m) :=
  .pair (.minus (.plus .fst (.seq .snd .fst)) (.number (2*m))) (.seq .snd .snd)

def finish (pre : Pre n p m) (r : Standalone m) : Solver n p m :=
  pre.seq ((Code.pair .fst (.seq .snd r)).seq (reset m))

def finishH (P Q H : ℕ[X]) (C G G' n p m d b : ℕ) :=
  let h := Grid.preprocessBits C G n p m b
  h + unitH P Q H m d G' h

def Returns (full : Bool) (a : Data n p m K) (R : Run (ℕ × Support m)) (w b : ℕ) :=
  R.val.1 = Pencil.rank a (Support.all m) ∧ R.work ≤ w ∧ R.peak ≤ b ∧
    (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2)

def Ranked (full : Bool) (a : Data n p m K) (R : Run (ℕ × Support m)) (w b : ℕ) :=
  R.val.1 = Pencil.rank a (Support.all m) ∧ R.work ≤ w ∧ R.peak ≤ b ∧
    (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2 ∧ Pencil.First a R.val.2)

theorem finish_ok (hp : Prepared pre t C G)
    (hq : Stage.Achieves q (2*m) 0 w P) (hu : Stage.Achieves u 2 0 w' Q)
    (hh : Envelopes Q H) (hf : Inspects f v G')
    (hr : Simulated (answer full q u f) r D) (ha : InputBound g b a) :
    Ranked full a ((finish pre r).run (height g) a) (t+unitW full D d m w w' v+3)
      (finishH P Q H C G G' n p m d b) := by
  obtain ⟨B,hpre,hB,hc⟩ := hp K g b a ha
  obtain ⟨y,hy,hk⟩ := unit_ok hq hu hh hf hr hB
  have h₁ : Meets ((Code.fst : Code (Both Index (Buf m)) _).run
      (height g) ((base a).rank,B.buf)) (base a).rank 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.snd : Code (Both Index (Buf m)) _).run
      (height g) ((base a).rank,B.buf)) B.buf 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Meets ((reset m).run (height g) ((base a).rank,y))
      (Pencil.rank a (Support.all m),y.2) 3 0 := by
    change ((base a).rank + y.1 - 2*m,y.2) = _ ∧ 3 ≤ 3 ∧ 0 ≤ 0
    rw [hk.1,← shifted_rank hc,Nat.add_sub_cancel_left]
    exact ⟨rfl,le_rfl,le_rfl⟩
  have hout := Code.seq_meets hpre
    (Code.seq_meets (Code.pair_meets h₁ (Code.seq_meets h₂ hy)) h₃)
  unfold Ranked finish
  rw [hout.1]
  refine ⟨rfl,hout.2.1.trans (by omega),hout.2.2.trans ?_,fun he => ?_⟩
  · dsimp only [finishH,Grid.preprocessBits]
    omega
  · have ho := first_of_instance hc (hk.2 he)
    exact ⟨ho.optimal,ho.optimal.witness,ho⟩

end Rank2.Assembly

