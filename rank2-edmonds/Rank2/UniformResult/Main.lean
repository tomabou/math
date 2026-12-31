import Rank2.UniformResult.Verified
import Rank2.UniformResult.Basis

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

/-- All data values, all output bits and the operation count are
independent of the optional height monitor. -/
def Stable (f : Resize.Algorithm) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (h g : K → ℕ) {n p m : ℕ} (x : Data n p m K),
    Same (f K h x) (f K g x)

theorem stable (hu : Works u ε A P) (B : Config) (full : Bool) :
    Stable (online B u full) :=
  fun _K _ _ h f _n _p _m x => resize_same x B fun _d z => solve_same hu B h f z

theorem Stable.dense {f : Resize.Algorithm} (hf : Stable f) (h g : K → ℕ)
    (x : Audit.Dense.Buffers n p m K) :
    Same (Resize.dense f h x) (Resize.dense f g x) :=
  (UniformDense.materialize_same x).pass fun _ =>
    UniformDense.launchWith_same (hf K h g)

/-- Both input formats and both output modes for all sizes share
a single pair of algorithms, the multiplication configuration and the
compressed solver. Their choice depends on the slack only. -/
theorem main (hε : 0 < ε) (ht : OnlineExtension.Target ε) :
    ∃ (B : Config) (u : Engine) (A : ℝ), 0 < A ∧
      ∀ full, Stable (online B u full) ∧ Resize.Verified (online B u full) full
        (fun n p m => A * Resize.fastTime ε full n p m) := by
  obtain ⟨B,C,D,hv⟩ := setup hε
  obtain ⟨u,A,P,hA,hu⟩ := ht
  exact ⟨B,u,_,add_pos hA hv.factor_pos,fun full =>
    ⟨stable hu B full,verify hv hu hA rfl full⟩⟩

end Rank2.UniformResult
