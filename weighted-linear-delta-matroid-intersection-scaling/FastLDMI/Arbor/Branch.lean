import FastLDMI.Arbor.Pair
import FastLDMI.Arbor.Point

/-! # The view exposed by a branch -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V K U : Type} [Field K] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V}
  {L M : Matrix V V K} {q : V → ℤ} {e : U → V} {k a : U}
  {f : V → K} {l : ℤ} {x : Bed V K} {t : Twig V K}

namespace Branch
variable (y : Branch P C h q L l f x M) (s : Span C e) (b : e k = h)
include y s b

theorem price : q ∘ e = grow (x.q ∘ e) k l := by
  ext i
  rw [Function.comp_apply,y.prices _ (s.mem i),grow,Function.comp_apply,
    ← b]; simp only [s.inj.eq_iff]

theorem row : Ready (x.q ∘ e) k (f ∘ e) := by
  refine ⟨by simp only [Function.comp_apply,b,y.ready.1],fun i n => ?_⟩
  rw [Function.comp_apply,b]
  exact y.ready.2 _ (s.mem _) n

theorem rise : (P.tile e x.q L).rise k l = P.tile e q L :=
  P.rise e x.q L _ _ (y.price s b)

theorem lower : ((P.tile e x.q M).act (basis (fan k (f ∘ e)))) = P.tile e x.q L :=
  P.update e x.q M (y.map s k b)

theorem good : ((P.tile e x.q L).rise k l).Good k := by rw [y.rise s b]; exact y.top s k b

variable [Fintype V]
omit s b in
theorem face : Face P C h q L := by
  refine ⟨y.center,fun _ => y.low.mate,fun _ p v => (y.ordinary _ p v).elim,
    fun i p => ?_,fun z => (y.ordinary _ y.center z).elim,?_,y.top⟩
  · have w := y.parity i p
    rw [y.prices _ y.center,y.prices _ p,if_pos rfl]
    split <;> omega
  intro U _ _ e s
  obtain ⟨k,b⟩ := s.fill _ y.center
  rw [y.map s k b,det_mul]
  exact (fan_unit (y.row s b).unit).mul (y.low.unit s)

end Branch

variable [Fintype V]

theorem Real.face (y : Real P C h q L t) (p : Alt P.mat) : Face P C h q L := by
  cases y with
  | point z => exact z.face p _
  | pair z => exact z.face p
  | fork z _ => exact z.face

end
end FastLDMI.Arbor
