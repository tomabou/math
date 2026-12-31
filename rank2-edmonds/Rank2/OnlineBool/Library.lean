import Rank2.OnlineBool.Search
import Rank2.OnlineFast.LabelBound
import Rank2.Internal.TriangleCost

/-! Common labelling, bit search and the two types of product oracle. -/
set_option autoImplicit false
namespace Rank2.OnlineBool
open Online Internal.BoolMM Internal OnlineFast Polynomial Cut Growth
variable (B : UniformMM.Config) {m d c k C : ℕ} {s ε : ℝ}

noncomputable def library (k d m : ℕ) : Library d m :=
  ⟨multiply B m,fun o => test o (multiply B m) (groups k d (tally m))⟩

def probeEC (hk : 2 ≤ k) (d : ℕ) (o : Fin m) (hc : 16384 ≤ c) :
    EC ((library B k d m).probe o) c 4096 := by
  have hn : 0 < tally m := by
    have hm := o.pos
    unfold tally
    positivity
  have hx : EC (Internal.BoolMM.search (n:=tally m) o (multiply B m)) c 66 :=
    (searchEC B o hn).mono (by omega) le_rfl
  change EC (test o _ _) _ _
  emit_ec [hx,@groupRun]

def Works (k : ℕ) (D : ℝ) (P : ℕ[X]) (s : ℝ) :=
  ∀ d m : ℕ, 2*k ≤ d → ∃ w, Correct (library B k d m) w P ∧
    (w:ℝ) ≤ D*(width m:ℝ)^s

theorem rate (hε : 0 < ε) (hs : 2 ≤ s) (hb : UniformMM.Solves B C 1 1 1 s)
    (hk : Radix k (ε/2)) : ∃ D P, 0 < D ∧ Works B k D P (s+ε) := by
  let D : ℝ := 200+4*(3*C+99)
  have hD : 0 < D := by unfold D; positivity
  choose w hw hh using fun m => available B m hb hs
  obtain ⟨E,P,hE,hl⟩ := labels hk
  have hw' : Growth id s w := ⟨D,hD,hh⟩
  have hw'' := (hw'.lift (by linarith : s ≤ s+ε)).add (search_growth hs hw' hε)
  obtain ⟨F,hF,hf⟩ := hw''
  refine ⟨F+E*2^(1+ε/2),P,by positivity,fun d m hd => ?_⟩
  obtain ⟨u,hu,he⟩ := hl d (tally m) hd
  refine ⟨w m+indexedW m (w m)+u,⟨?_,?_⟩,?_⟩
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


theorem library_speed (hε : 0 < ε) :
    ∃ B k D P, 2 ≤ k ∧ 0 < D ∧ Works B k D P (9/4+ε) := by
  obtain ⟨B,C,_,hb⟩ := UniformMM.square (half_pos hε)
  obtain ⟨k,hk⟩ := radix_for (half_pos (half_pos hε))
  have hs : (2:ℝ) ≤ 9/4+ε/2 := by linarith
  obtain ⟨D,P,hD,h⟩ := rate B (half_pos hε) hs hb hk
  rw [show (9:ℝ)/4+ε/2+ε/2 = 9/4+ε by ring] at h
  exact ⟨B,k,D,P,hk.min,hD,h⟩

end Rank2.OnlineBool
