import FastLDMI.Blocking.Pipe.Series.Rolled

/-! Rows reserved for later use are unchanged if both contacts vanish on them. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c h j i r q z ℓ C G L M : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
namespace Archive

variable {m₀ : State d K} {c₀ : Context d K} {z₀ : BandInput d V W D K}
  {bal : Curve.Balanced d} {R₀ : SetOf d}

open BandInput
variable {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d}

variable {r₀ : Claim d D} {E₀ : Table d.capacity K}
namespace Arrival
variable (s : Arrival m₀ c₀ z₀) (g : Ready m₀ bal c₀)
  (a : Budget d x θ C)
  (t : z₀.Certified x a.rates.shape C (current z₀) y₀ out₀)
  (w : WonAt z₀ r₀ P₀)
include s g a t w

theorem cold (f : Fence c₀ z₀ H₀ F₀)
    (v : ∀ i ∈ F₀, Tree.Cold.Late P₀ (z₀.raw r₀.left) (z₀.raw r₀.right) i) :
    Cold (roll θ a.rates.shape z₀ y₀.value r₀ P₀).value a.rates.shape
      (H₀ \ z₀.sources) F₀ := by
  intro j u i m q
  have r : Tree.Cold.Late (MM.Schur.mask (flags P₀).value)
      (route z₀ r₀ P₀).value.start (route z₀ r₀ P₀).value.finish i := by
    rw [flags_value];exact v i m
  exact (Tree.Cold.turn_late a.permit a.allowance.spare (s.height g a t w) w.aux.1
    w.aux.2 s.upper r j q).trans
      (s.unlit g a.rates t j (sdiff_subset_sdiff f.cut.sub Subset.rfl u) i (f.future m)
        (f.order j (mem_sdiff.mp u).1 i m) q)

theorem roll_bill :
    (roll θ a.rates.shape z₀ y₀.value r₀ P₀).cost +
    Wall.capital C d.capacity d.globalRank (roll θ a.rates.shape z₀ y₀.value r₀ P₀).value ≤
    Wall.capital C d.capacity d.globalRank m₀.cache + 2000*C*(d.levels*supportCost d) +
      4400*C*(d.capacity*d.globalRank*P₀.card) + 400*d.capacity := by
  have h := Drive.Input.turn_time a.permit a.allowance.spare (s.height g a t w) s.global
    w.aux.1 w.aux.2 (standard a.rates.shape)
  rw [flags_value,s.vault g a.rates t] at h
  have y := corners_time w.2.1.1 r₀.left
  have z := a.permit.positive
  simp only [roll,flags_time]
  have b : (route z₀ r₀ P₀).cost ≤ 50*d.capacity+230 := by
    simp only [route];scalar_charges
  scalar_charges

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
