import Rank2.Internal.ExchangeBasis

/-! The ratio of an exchanged row is unchanged by a neighbor's motion.
Extract its first derivative in the common chart. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}
open Pulse (endR endL moved)
open Pencil Transfer Bridge
open Rank2.Prime (Ext inc ind lhs rhs mid upper lower newCells Ray)
open scoped Matrix
variable {a : Left m K} {b : Right m K} {C U : Mid m K} {F G : Frames m K}
    {V : Mid m (Ext K)}

open Rank2.Prime (Taylor)

def slope (W : Cells m K) (i j k : Fin m) :=
  (W k i * W i j) 1 0 + (W i k * W k j) 1 0 + (W i j * W j k) 1 0

theorem slope_eq (W : Cells m K) (i j k : Fin m) :
    slope W i j k = H W k i * P W i j + R W k i * H W i j +
      (H W i k * P W k j + R W i k * H W k j) + (H W i j * P W j k + R W i j * H W j k) := by
  simp only [slope,H,P,R,Matrix.mul_apply,Fin.sum_univ_two]

theorem slope_taylor (hw : Silent W (Support.all m)) (i j k) :
    ∃ z, Taylor (H (motion W k) i j) (H W i j) (slope W i j k) z := by
  obtain ⟨a,C,b,F,G,t,hf,hv,he⟩ := hw.witness
  subst W
  obtain ⟨V,hr⟩ := Rank2.Prime.ray C (pin k)
  have ht := hr.hit a b i j
  have hf' := Pulse.sample_framed hr hf hv
  have hh := shifted_cells (hf.map (inc K)) (Pulse.sample_ray hr)
    (by rw [Pulse.lift_cells]; exact Pulse.lift_standard _ hw.standard) hf' rfl
  rw [Pulse.lift_cells] at hh
  rw [hf'.hit _ rfl rfl,hf.hit _ rfl rfl,Rank2.Prime.linear_pin,
    hf.triple _ rfl rfl rfl,hf.triple _ rfl rfl rfl,hf.triple _ rfl rfl rfl] at ht
  rw [motion,H,Rank2.Prime.clean_H,←hh]
  exact ⟨_,ht⟩

namespace Match
variable (h : Match W Z t)
include h

theorem center_eq (hk : k ≠ t) :
    Pulse.step (Pulse.lift (inc K) Z) k (ind K) =
    Pulse.step (Pulse.lift (inc K) W) k (ind K) := by
  simp [Pulse.step,Pulse.lift,R,h.fixed hk hk]

theorem basis_eq {x' : Ext K} (hk : k ≠ t) (hi : i ≠ t) :
    basis (Pulse.lift (inc K) Z) k x' i = basis (Pulse.lift (inc K) W) k x' i := by
  simp [basis,Pulse.lift,endR,endL,h.fixed hk hi,h.fixed hi hk]

theorem shifted_eq (hk : k ≠ t) (hi : i ≠ t) (hj : j ≠ t) (z : Ext K) :
    shifted (Pulse.lift (inc K) Z) k z i j = shifted (Pulse.lift (inc K) W) k z i j := by
  rw [shifted,shifted,h.basis_eq hk hi,h.basis_eq hk hj]
  simp [Pulse.moved,Pulse.lift,h.fixed hk hi,h.fixed hi hk,h.fixed hi hj,h.fixed hk hj]

theorem moved_match (hk : k ≠ t) : Match (motion W k) (motion Z k) t := by
  have hm := sample_motion h.old.silent k
  have hn := sample_motion h.new k
  have h₁ := (Pulse.sample_eq h.old.silent h.old.prime h.old.kind hm).1
  have h₂ := (Pulse.sample_eq h.new h.rigid.prime h.rigid.kind hn).1
  refine ⟨⟨hm.silent,by rw [h₁]; exact h.old.prime,hm.keeps.active h.old.marked⟩,hn.silent,
    by rw [h₁,h₂,h.same],?_⟩
  intro i j hi hj
  simp only [motion,h.center_eq hk,clean,Rank2.Prime.feedback,delta,
    h.shifted_eq hk hi hj,h.shifted_eq hk hj hj]

theorem moved_scale (hs : Scale W Z t x) (e : Edge W k t) (i) :
    H (motion Z k) i t = inc K x * H (motion W k) i t := by
  have hm := sample_motion h.old.silent k
  have hn := sample_motion h.new k
  have hk := h.old.prime.ne e
  obtain ⟨v,hv⟩ := (h.moved_match hk).scale
  have hh : v = inc K x := by
    apply mul_right_cancel₀ (hm.keeps.edge (h.old.prime.symm e))
    rw [←hv.reverse hm.silent.standard hn.silent.standard,
      Pulse.hit hm.forward,Pulse.hit hn.forward,
      Pulse.center (Pulse.lift_standard _ h.old.standard) ((Pulse.to_lift _ _).edge (h.old.prime.symm e)),
      Pulse.center (Pulse.lift_standard _ h.new.standard) ((Pulse.to_lift _ _).edge
        (h.edge (h.old.prime.symm e))),h.center_eq hk,Pulse.lift_H,Pulse.lift_H,
      hs.reverse h.old.standard h.new.standard,map_mul]
    have he : P (Pulse.lift (inc K) Z) k k = P (Pulse.lift (inc K) W) k k := by
      simp [P,Pulse.lift,h.fixed hk hk]
    rw [Pulse.c,Pulse.B,Pulse.c,Pulse.B,he]
    ring
  rw [hv.edge,hh]

theorem slope (hs : Scale W Z t x) (e : Edge W k t) (i) :
    Exchange.slope Z i t k = x * Exchange.slope W i t k := by
  obtain ⟨z,ht⟩ := slope_taylor h.new i t k
  obtain ⟨w,hu⟩ := slope_taylor h.old.silent i t k
  rw [h.moved_scale hs e] at ht
  simpa using (ht.unique ((Taylor.const x).mul hu)).2.1

end Match
end Rank2.Internal.Exchange
