import Rank2.UniformExtension.Program
import Rank2.UniformPre.Height
import Rank2.Assembly.Theorem

/-! Run a supplied pair of search programs at the width of the compressed
core. Outside the search, compression and extension setup are constructed
dynamically from the dimensions and the detected characteristic. -/
set_option autoImplicit false
namespace Rank2.Dynamic
open Matrix Run Pencil Compress Assembly Extension Recovery Polynomial
open UniformExtension (Coupled Side display allowance)
open UniformDense (pass tick)
variable {K : Type} [Field K] {n p m d w v t b C G D c : ℕ}
    {a : Data n p m K} {B : Basic m K} {g : Gauge K}
    {P Q H : ℕ[X]} {q u : Pass d m} {f : Inspect m}
    {w' : ℕ} {full : Bool} {r : Side d m (UniformExtension.width d)}
    {cfg : UniformMM.Config} {s U : ℝ}
attribute [local irreducible] Pencil.rank


structure Device (m : ℕ) where
  size : ℕ
  source : Procedure size m
  target : Side size m (UniformExtension.width size)

/-- To copy a compressed array to the pair-indexed input buffer, compute
each striped index by projections, a test, possibly adding m, and a move.
The read charges for loading the resulting pair of indices and the entry.
The two nested loops also pay the standard tabulation cost per slot. -/
def copy (h : K → ℕ) (x : UniformPre.Square K m) :
    Run ((Mat (Line m) (Line m)) K) :=
  tab fun i => tab fun j =>
    tick 16 (UniformDense.read h x (UniformPre.stripe m i) (UniformPre.stripe m j))

def copyW (m : ℕ) := m*2*(m*2*(21+2)+2)

theorem copy_ok {x : UniformPre.Square K m}
    (hx : Small g b (UniformPre.view (UniformPre.stripe m) (UniformPre.stripe m) x)) :
    Meets (copy (height g) x) (UniformPre.view (UniformPre.stripe m)
      (UniformPre.stripe m) x) (copyW m) b := by
  rw [copyW,← line_size]
  exact tab_meets fun i => tab_meets fun j => ⟨rfl,le_rfl,hx i j⟩

def pack (h : K → ℕ) (x : UniformPre.Storage K m) : Run (Buf m K) :=
  pass (copy h x.first) fun a =>
  pass (copy h x.second) fun b =>
  pass (copy h x.third) fun c =>
    .step (a,b,c) 8

def packW (m : ℕ) := 3*copyW m+20

theorem pack_ok {x : UniformPre.Storage K m} (hx : (UniformPre.decoded x).Small g b) :
    Meets (pack (height g) x) (UniformPre.decoded x).buf (packW m) b := by
  have ha := copy_ok (x:=x.first) hx.1
  have hb := copy_ok (x:=x.second) hx.2.1
  have hc := copy_ok (x:=x.third) hx.2.2
  simp only [pack,pass,step,Meets,packW,ha.1,hb.1,hc.1]
  unfold Meets at ha hb hc
  exact ⟨rfl,by omega,by omega⟩

variable [DecidableEq K]

def charge (full : Bool) (D d m w w' v : ℕ) :=
  allowance D d m (answerW full m w w' v)

theorem supplied (hq : Stage.Achieves q (2*m) 0 w P) (hu : Stage.Achieves u 2 0 w' Q)
    (hh : Envelopes Q H) (hf : Inspects f v G)
    (hr : Coupled D (answer full q u f) r) (hB : B.Small g b) :
    ∃ y, Meets (display (answer full q u f) r (height g) B.buf) y (charge full D d m w w' v)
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
  refine ⟨y,hw.weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hy.2.1 _))) ?_,descend hk⟩
  exact max_le (Nat.le_add_right ..) (hy.2.2.trans (Nat.le_add_left ..))

end Rank2.Dynamic
