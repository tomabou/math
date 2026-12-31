import Rank2.Resize.Fast
import Rank2.OnlineExtension.Interface

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.UniformResult
open UniformMM (Config)
open Polynomial OnlineExtension
open UniformDense (pass Same Post)
open Synth (Answers)
variable {n p m b C w d : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {B : Config} {A D E s ε : ℝ} {full : Bool} {P Q : ℕ[X]} {u : Engine}
    {a : Data n p m K}
attribute [local irreducible] Pencil.rank

/-- A single compression. The storage consists of three arrays with
two contiguous halves per axis. Each input read uses a test and
possibly an offset per index, charged by the online input routine.
The two handoffs pay four each, the rank adjustment and return twelve. -/
def solve (B : Config) (u : Engine) (full : Bool) (h : K → ℕ) (a : Data n p m K) :
    Run (ℕ × Support m) :=
  pass (UniformPre.compute B h a) fun z =>
  pass (u full m h (UniformPre.decoded z.2).buf) fun y =>
    .step (z.1+y.1-(m+m),y.2) 12

/-- A single dimension-independent algorithm for all rectangular
pencils and both output modes. -/
def online (B : Config) (u : Engine) (full : Bool) : Resize.Algorithm :=
  fun _K _ _ h _n _p _m a => RightBasis.run B h a fun _d x => solve B u full h x

theorem solve_same (hu : Works u ε A P) (B : Config) (h f : K → ℕ) (a : Data n p m K) :
    Same (solve B u full h a) (solve B u full f a) := by
  have ht : Same (UniformPre.compute B h a) (UniformPre.compute B f a) := by
    unfold UniformPre.compute
    apply Same.tick
    split
    · exact UniformPre.blank_same ..
    exact UniformPre.compress_same ..
  apply ht.pass
  intro z
  let x := (UniformPre.decoded z.2).buf
  have hr : Same (u full m h x) (u full m f x) :=
    ⟨(hu.same full m h f x).1,(hu.same full m h f x).2⟩
  exact hr.pass fun _ => Same.refl _

structure Controls (u : Engine) (full : Bool) (P : ℕ[X]) (m w : ℕ) : Prop where
  valid : ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {b : ℕ} {X : Basic m K},
    X.Small g b → Post (u full m (height g) X.buf) w (P.eval (m+b)) (Assembly.Keeps full X)

theorem controls (hu : Works u ε A P) (full : Bool) (m : ℕ) :
    ∃ w : ℕ, (w:ℝ) ≤ A * Resize.power ε full m ∧ Controls u full P m w := by
  obtain ⟨w,hw,h⟩ := hu.valid full m
  exact ⟨w,hw,⟨h⟩⟩

noncomputable def panel (C : ℕ) (D s : ℝ) := (7*C+3*D+5000)*2^s

theorem solve_ok (hb : UniformMM.Solves B C 1 1 1 s)
    (he : UniformElim.Solves B C D s) (hs : 2 ≤ s) (hD : 0 < D)
    (hu : Controls u full P m w) (ha : Pencil.InputBound g b a) :
    let y := solve B u full (height g) a
    let H := UniformPre.peak C n p m b
    Answers full a y (⌊panel C D s*(extent n p m:ℝ)^s⌋₊+w+20) ∧ y.peak ≤ H + P.eval (m+H) := by
  let N := UniformPre.span n p m
  let z := UniformPre.compute B (height g) a
  have h : UniformPre.Ready B C D s N := ⟨by unfold N UniformPre.span;omega,hb,he⟩
  have hx := h.compute_ok ha
  let H := UniformPre.peak C n p m b
  have ht : UniformPre.heightCore C n p m b ≤ H := Nat.le_add_right ..
  have hx' : (UniformPre.decoded z.val.2).Small g H :=
    ⟨hx.val.short.1.mono ht,hx.val.short.2.1.mono ht,hx.val.short.2.2.mono ht⟩
  have hy := hu.valid hx'
  let r := u full m (height g) (UniformPre.decoded z.val.2).buf
  have hr : z.val.1+r.val.1-(m+m)=Pencil.rank a (Support.all m) := by
    rw [hy.val.1,← Assembly.shifted_rank hx.val.universal,← two_mul,Nat.add_sub_cancel_left]
  have hw : z.work ≤ ⌊panel C D s*(extent n p m:ℝ)^s⌋₊ := by
    refine hx.work.trans (le_trans ?_ (Nat.le_floor (UniformPre.scaled hs hD C n p m)))
    unfold UniformPre.runW
    omega
  refine ⟨⟨hr,?_,fun h' => ?_⟩,?_⟩
  · change z.work+4+(r.work+4+12) ≤ _
    have hyw : r.work ≤ w := hy.work
    omega
  · have ho := Assembly.first_of_instance hx.val.universal (hy.val.2 h')
    refine ⟨ho.optimal,?_,ho⟩
    change Pencil.Witness a (z.val.1+r.val.1-(m+m)) r.val.2
    rw [hr]
    exact ho.optimal.witness
  · change max z.peak (max r.peak 0) ≤ _
    rw [Nat.max_zero]
    exact max_le ((hx.peak.trans ht).trans (Nat.le_add_right ..)) (hy.peak.trans (Nat.le_add_left ..))

end Rank2.UniformResult
