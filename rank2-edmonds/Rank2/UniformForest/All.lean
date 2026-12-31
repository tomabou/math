import Rank2.UniformForest.Marks

/-! Label collection through any injection into a dense range.
Different logical items can have different costs. Unused slots have
height zero and a fixed small cost, including their membership test. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N c : ℕ}
    {A : Wire} {x : A K} {y : Storage A K}
    {I J : Type} {view : α → I} {i : I} {f : Select A I}
    {v : Run α}

namespace Names

variable [Fintype I] {e : I ↪ Fin m} {r : Fin m → Run α}

def Idle (e : I ↪ Fin m) (r : Fin m → Run α) :=
  ∀ v : Fin m, v ∉ Set.range e → (r v).work ≤ 1024 ∧ (r v).peak = 0

theorem Idle.peak (h : Idle e r) :
    (fill r).peak = Finset.univ.sup (fun i => (r (e i)).peak) := by
  rw [(Measure.totals r).2]
  refine le_antisymm (Finset.sup_le fun i _ => ?_)
    (Finset.sup_le fun i _ =>
      Finset.le_sup (f:=fun j => (r j).peak) (Finset.mem_univ (e i)))
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    exact Finset.le_sup (f:=fun j => (r (e j)).peak) (Finset.mem_univ j)
  rw [(h i hi).2]
  exact Nat.zero_le _

theorem Idle.work (h : Idle e r) :
    (fill r).work ≤ (∑ i, (r (e i)).work) + 1040*(m+1) := by
  classical
  rw [(Measure.totals r).1]
  let s := Finset.univ.map e
  let t := Finset.univ \ s
  have hc : t.card ≤ m := (Finset.card_le_univ t).trans_eq (Fintype.card_fin _)
  have hv : (∑ i ∈ t, (r i).work) ≤ ∑ _i ∈ t, (1024 : ℕ) := Finset.sum_le_sum (by
    intro i hi
    refine (h i ?_).1
    rintro ⟨j,rfl⟩
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩))
  have he : (∑ i ∈ t, (r i).work) + (∑ i, (r (e i)).work) = ∑ i, (r i).work := by
    have ht := Finset.sum_sdiff (Finset.subset_univ s) (f:=fun i => (r i).work)
    simpa only [s,Finset.sum_map] using ht
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hv
  omega

theorem Idle.paid (h : Idle e r) {w : I → ℕ}
    (hc : ∀ i, Credit N c b (w i) (r (e i)).work) :
    Credit N c (m*(b+1)+1) (∑ i, w i) (fill r).work := by
  let q := N+∑ i,w i
  have h₁ : ∀ i, (r (e i)).work ≤ (c*w i+b)*rate q := by
    intro i
    have hi := Finset.single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (hc i).trans (Nat.mul_le_mul_left _ (rate_mono (Nat.add_le_add_left hi _)))
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h₁ i)
  simp only [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hs
  have hh : Fintype.card I ≤ m := (Fintype.card_le_of_injective e e.injective).trans_eq
    (Fintype.card_fin m)
  refine h.work.trans ?_
  have hg : 1040*(m+1) ≤ (m+1)*rate q := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ ((show 1040 ≤ 16384 by decide).trans (rate_large _))
  refine (Nat.add_le_add hs hg).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_right b hh;rw [Nat.mul_succ];omega)

theorem collect {g : I → Select A J} {i : I → J}
    (hg : ∀ j, Names N c b h (g j) x (i j) (r (e j))) (hr : Idle e r) :
    Names N c (m*(b+1)+1) h (Flow.collect g) x i (fill r) := by
  choose w hw hp using hg
  refine ⟨_,?_,hr.paid hp⟩
  rw [hr.peak]
  exact Trace.collect hw

end Names
end Rank2.UniformForest
