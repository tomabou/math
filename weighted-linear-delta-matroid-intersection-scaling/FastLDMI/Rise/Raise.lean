import FastLDMI.Rise.Exposure

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Rise
open Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h i j k : V}
  {P R : Rep V K} {A : Matrix V V K} {x y : H V → K} {f r : V → K} {q : V → ℤ}
  {J : Finset V} {T S : Table V K} {b : ℤ}

open Arbor
variable {W : Type} [Fintype W] [DecidableEq W]
  {F G : Input V K} {C : V → Prop} {e : W → V} {L M N : Matrix V V K}
  {B : Bed V K} {U D : Store V K} {s t : V → ℤ}

theorem ordinary (a : Surface F C B L) (v : Span C e) (p : Alt F.mat) :
    (F.tile e B.q L).Ordinary := by
  obtain ⟨y,h⟩ := a.heads v
  rw [← a.weave v]
  exact (Table.ordinary_join (fun j => (a.children v h j).toOrdinary)).act
    (slide_count (a.skew v p)) (slide_preserves (a.skew v p) (a.allowed v))

structure Raise (F G : Input V K) (C : V → Prop) : Prop where
  alt : Alt F.mat
  mat : G.mat = F.mat
  back : Function.Involutive F.mate
  same : G.mate = F.mate
  more : ∀ i, C i → F.pay i ≤ G.pay i

def increase (F G : Input V K) (e : W → V) : ℤ :=
  ∑ i, (G.pay (e i) - F.pay (e i))

def bridge (L M : Matrix V V K) (e : W → V) :=
  M.submatrix e e * (L.submatrix e e)⁻¹

theorem bridge_unit (u : IsUnit (L.submatrix e e).det)
    (v : IsUnit (M.submatrix e e).det) : IsUnit (bridge L M e).det := by
  rw [bridge,det_mul]
  exact v.mul (isUnit_nonsing_inv_det _ u)

theorem bridge_inv (u : IsUnit (L.submatrix e e).det) :
    (bridge L M e)⁻¹ = bridge M L e := by
  rw [bridge,Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ u]; rfl

theorem bridge_comp (u : IsUnit (M.submatrix e e).det) :
    bridge M N e * bridge L M e = bridge L N e := by
  rw [bridge,bridge,Matrix.mul_assoc,← Matrix.mul_assoc (M.submatrix e e)⁻¹,
    nonsing_inv_mul _ u,Matrix.one_mul]; rfl

namespace Raise
variable (a : Raise F G C) (v : Span C e)
include a v

theorem nonneg : 0 ≤ increase F G e := sum_nonneg fun i _ => sub_nonneg.mpr (a.more _ (v.mem i))

theorem fee (J : Finset W) :
    cost (G.pay ∘ e) J ≤ cost (F.pay ∘ e) J + increase F G e := by
  have u : (∑ i ∈ J, (G.pay (e i) - F.pay (e i))) ≤ increase F G e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sub_nonneg.mpr (a.more _ (v.mem i)))
  rw [sum_sub_distrib] at u
  simp only [cost,Function.comp_apply]
  omega

theorem transfer (u : IsUnit (L.submatrix e e).det) (p : Surface G C B M)
    (f : Respects (q ∘ e) (B.q ∘ e) (bridge M L e)) :
    Transfer (F.tile e q L) (G.tile e B.q M) (bridge L M e) (increase F G e) := by
  refine ⟨bridge_unit u (p.unit v),by rw [bridge_inv u]; exact f,?_,?_,
    ordinary p v (a.mat ▸ a.alt)⟩
  · intro J l
    change F.paired e J at l
    exact ⟨by simpa only [Input.tile,Input.paired,a.same] using l,a.fee v J⟩
  simp only [Input.tile,a.mat,bridge]
  exact Stability.change_screen u _
end Raise


end
end FastLDMI.Rise
