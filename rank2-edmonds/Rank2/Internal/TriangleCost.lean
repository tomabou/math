import Rank2.Internal.FieldTest
import Rank2.Internal.Polynomial

/-! Adding the cost of the digit searches. In particular the overhead
from the integer representation of the labels can be absorbed into any
positive slack. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.BoolMM
open Code Run Cut Frag Polynomial Growth

variable {m n d w h W H : ℕ} {K : Type} [Field K] [DecidableEq K] {A : Wire} {x : A K}
    {g : Gauge K} {E F G : Relation m} {q : Product m} {T U : Test m} {a b : Values m K}
    {P : ℕ[X]} {l : Fast.Labels d (tally m)} {z : Fin d → K} {s ε : ℝ}

theorem digits_growth (hε : 0 < ε) :
    Growth id ε (fun m : ℕ => digits (tally m)) := by
  have h0 : (1:ℝ) < 2^(ε/2) := Real.one_lt_rpow (by norm_num) (half_pos hε)
  obtain ⟨D,hD,h⟩ := MM.absorb 1 (by norm_num : (0:ℝ) ≤ 1) h0
  refine ⟨D*2^(ε/2),by positivity,fun m => ?_⟩
  let t := Nat.log 2 (tally m)
  have ht : (digits (tally m):ℝ) ≤ D*((2:ℝ)^t)^(ε/2) := by
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (t:ℝ),Real.rpow_mul_natCast (by norm_num)]
    simpa [digits,t] using h t
  have hp : 2^t ≤ 2*(width m)^2 := by
    by_cases hn : tally m = 0
    · simp [t,hn]; unfold width; nlinarith
    · exact (Nat.pow_log_le_self 2 hn).trans (by unfold tally width; nlinarith)
  have hu : (2:ℝ)^t ≤ 2*((width m:ℝ)^2) := by exact_mod_cast hp
  apply ht.trans
  have hv := Real.rpow_le_rpow (by positivity) hu (half_pos hε).le
  rw [Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul (x := (width m : ℝ)) (by positivity),
      show ((2:ℕ) : ℝ)*(ε/2) = ε by norm_num; ring] at hv
  rw [mul_assoc D]
  exact mul_le_mul_of_nonneg_left hv hD.le

theorem search_growth {w : ℕ → ℕ} (hs : 2 ≤ s)
    (hw : Growth id s w) (hε : 0 < ε) :
    Growth id (s+ε) (fun m => indexedW m (w m)) := by
  have hm := one (id : ℕ → ℕ)
  have hs' : (1:ℝ)+1 ≤ s := by linarith
  have ha : (0:ℝ) ≤ 1 := by norm_num
  have hb : 0 ≤ s := by linarith
  have hc : s ≤ s+ε := by linarith
  have hd : 2 ≤ s+ε := hs.trans hc
  have region (k : ℕ) := (hm.mul ((hm.right k).plus ha 2)).lift hs'
  have hc₁ := (((hm.mul hm).lift hs').right 11).add
    (((hm.right 11).plus ha 4).lift (by linarith : 1 ≤ s))
  have hf := ((((hm.mul hm).lift hs').left 2).right 3).add (region 13)
  have ho := (hf.add hf).add (hw.add hc₁)
  have hl := (digits_growth hε).right 2
  have hs₂ := ((hl.mul (ho.plus hb 2)).lift (by linarith : ε+s ≤ s+ε)).add
    (((hl.right 3).plus hε.le 4).lift (by linarith : ε ≤ s+ε))
  exact (((region 4).add (region 4)).lift hc).add hs₂

structure Library (d m : ℕ) where
  multiply : Product m
  probe : Fin m → Code (Source d m) (Result m)

structure Correct (L : Library d m) (w : ℕ) (P : ℕ[X]) : Prop where
  bool : Valid L.multiply w
  labelled :
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h H : ℕ) (z : Fin d → K)
      (o : Fin m) (E F G : Relation m) (a b : Values m K),
      Stage.Alphabet g h z → Stage.Bounded g H (vector a b) →
      Yields g (L.probe o) (instanceOf z E F G a b) (Found (mismatch E F G a b))
        w (P.eval (h+tally m+H))

def LibrarySpeed (s : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d m : ℕ, c ≤ d → ∃ (L : Library d m) (w : ℕ), Correct L w P ∧
      (w:ℝ) ≤ D*(width m:ℝ)^s

theorem library (hε : 0 < ε) (hs : 2 ≤ s)
    (h : Speed s) (hl : Fast.LabelSpeed (ε/2)) : LibrarySpeed (s+ε) := by
  obtain ⟨D,hD,h⟩ := h
  choose q w hw hh using h
  obtain ⟨a,E,P,hE,hl⟩ := hl
  have hw' : Growth id s w := ⟨D,hD,hh⟩
  have hw'' := (hw'.lift (by linarith : s ≤ s+ε)).add (search_growth hs hw' hε)
  obtain ⟨F,hF,hf⟩ := hw''
  refine ⟨a,F+E*2^(1+ε/2),P,by positivity,fun d m hd => ?_⟩
  obtain ⟨l,u,hu,he⟩ := hl d (tally m) hd
  refine ⟨⟨q m,fun o => test o (q m) l⟩,w m+indexedW m (w m)+u,⟨?_,?_⟩,?_⟩
  · exact fun K _ _ g A B => (hw m K g A B).weaken (by omega) le_rfl
  · intro K _ _ g h H z o A B C a b hz hv
    exact (test_ok (hw m) hu hz o A B C hv).weaken (by omega) le_rfl
  have ht : (width (tally m) : ℝ) ≤ 2*(width m:ℝ)^2 := by
    exact_mod_cast (show width (tally m) ≤ 2*(width m)^2 by unfold tally width; nlinarith)
  have hj := Real.rpow_le_rpow (by positivity) ht (by linarith : 0 ≤ 1+ε/2)
  rw [Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast_mul (by positivity)] at hj
  have hv := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast Nat.le_add_right 1 m : (1:ℝ) ≤ width m)
    (by push_cast; linarith : ((2:ℕ):ℝ)*(1+ε/2) ≤ s+ε)
  rw [Nat.cast_add,add_mul,mul_assoc E]
  exact add_le_add (hf m) (he.trans (mul_le_mul_of_nonneg_left
    (hj.trans (mul_le_mul_of_nonneg_left hv (by positivity))) hE.le))

end Rank2.Internal.BoolMM
