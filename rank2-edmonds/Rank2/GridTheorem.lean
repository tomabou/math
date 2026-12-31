import Rank2.InputLength

/-!
# Full-grid theorem

This is a total, deterministic algorithm on arbitrary inputs in the
specified cost model. Its second time term is exponential. This bound is
used in the small-restriction case, not as a subcubic bound.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Polynomial Run Pencil Elim

def CorrectResult {n p m : ℕ} {K : Type} [Field K] (a : Data n p m K)
    (r : Run (ℕ × Support m)) (w : ℕ) : Prop :=
  r.val.1 = rank a (Support.all m) ∧ Optimal a r.val.2 ∧
  Witness a r.val.1 r.val.2 ∧ r.work ≤ w

namespace Grid
variable {n p m b w t : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

theorem Report.result {q : Solver n p m} {a : Data n p m K} (h : Report q g a w b) :
    CorrectResult a (q.run (height g) a) w ∧ Minimum a (q.run (height g) a).val.2 ∧
    (q.run (height g) a).peak ≤ b := by
  obtain ⟨s,hr,hmin,ho,hw⟩ := h
  unfold CorrectResult
  rw [hr.1]
  exact ⟨⟨rfl,ho,hw,hr.2.1⟩,hmin,hr.2.2⟩

def Works (q : Solver n p m) (w : ℕ) (P : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K),
    let R := q.run (fun _ => 0) a
    CorrectResult a R w ∧ Minimum a R.val.2) ∧
  (∀ a : Data n p m ℚ,
    let R := q.run bits a
    CorrectResult a R w ∧ Minimum a R.val.2 ∧ R.peak ≤ P.eval (inputLength a))

theorem empty (P : ℕ[X]) (m : ℕ) (he : n = 0 ∨ p = 0) :
    Works (trivial n p m) (1+3*m) P := by
  constructor
  · intro K _ _ a
    have hr := (empty_correct he a none).result
    exact ⟨hr.1,hr.2.1⟩
  · intro a
    exact ((empty_correct he a rational).weaken le_rfl (Nat.zero_le _)).result

theorem assembled {C G G' : ℕ} {P : ℕ[X]} {q : Pre n p m} (hq : Prepared q w C G)
    {f : Solve (Box m) (Box m)} (hf : Gauss f t (4*(4*width m)) (G'*(4*(4*width m))))
    (hP : ∀ a : Data n p m ℚ, gridBits C G G' n p m (inputLength a) ≤ P.eval (inputLength a)) :
    Works (assemble q f) (w + searchW (4*width m) m t + 3) P := by
  constructor
  · intro K _ _ a
    have h : InputBound none 0 a :=
      ⟨fun _ _ => le_rfl, fun _ _ => le_rfl,fun _ _ => le_rfl⟩
    have hr := (assemble_correct hq hf h).result
    exact ⟨hr.1,hr.2.1⟩
  · intro a
    exact ((assemble_correct hq hf (input_small a)).weaken le_rfl (hP a)).result

theorem cost (s D : ℝ) (hs : 2 ≤ s)
    (ht : (t:ℝ) ≤ D * ((4 * width m : ℕ):ℝ)^s) :
    ((searchW (4*width m) m t + 3 : ℕ):ℝ) ≤
      (2*(27 + D) * (4:ℝ)^s + 3) * ((3:ℝ)^m * (width m:ℝ)^s) := by
  let n := 4 * width m
  have hn : 0 < n := by unfold n width; omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by unfold n width; omega)
  have h1 : 1 ≤ (n:ℝ)^s := Real.one_le_rpow hn' (by linarith)
  have hl : (n:ℝ) ≤ (n:ℝ)^s := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (by linarith : (1:ℝ) ≤ s)
  have h3 : (1:ℝ) ≤ 3^m := one_le_pow₀ (by norm_num)
  have hB : (oneW n m t : ℝ) + 6 ≤ (27 + D) * (n:ℝ)^s := by
    unfold oneW
    push_cast
    change (t:ℝ) ≤ D*(n:ℝ)^s at ht
    linarith [square_le hn hs]
  have hw : 1 ≤ (width m:ℝ)^s := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ width m by unfold width; omega)) (by linarith)
  have hpow : (n:ℝ)^s = (4:ℝ)^s * (width m:ℝ)^s := by
    unfold n
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity)]
  change (((3^m+1)*(oneW n m t+6)+3:ℕ):ℝ) ≤ _
  push_cast
  calc
    _ ≤ 2*3^m * ((27+D)*(n:ℝ)^s) + 3 * (3^m * (width m:ℝ)^s) := by
      refine add_le_add (mul_le_mul (by linarith) hB (by positivity) (by positivity)) ?_
      exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le h3 hw)
    _ = _ := by rw [hpow]; ring

def GridBound (s : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ n p m : ℕ, ∃ (q : Solver n p m) (w : ℕ),
    Works q w P ∧ (w : ℝ) ≤ D*((extent n p m:ℝ)^s + 3^m*(width m:ℝ)^s)


theorem solver_of_square {s : ℝ} (hs : 2 < s) (hm : MM.Speed 1 1 1 s) : GridBound s := by
  obtain ⟨C,G,D,hd,hq⟩ := pre_speed hs hm
  obtain ⟨G',D',hd',hf⟩ := speed_of_square hs hm
  obtain ⟨P,hP⟩ := grid_polynomial C G G'
  let E := 2*(27 + D') * (4:ℝ)^s + 3
  let F := D + E + 4
  have he : 0 < E := by unfold E; positivity
  have hF : 0 < F := by unfold F; positivity
  refine ⟨F,P,hF,?_⟩
  intro n p m
  have hen : 1 + m ≤ extent n p m := by unfold extent; omega
  have hn : 1 ≤ (extent n p m:ℝ) := by exact_mod_cast (by omega : 1 ≤ extent n p m)
  have hn' : (extent n p m:ℝ) ≤ (extent n p m:ℝ)^s := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (by linarith : (1:ℝ) ≤ s)
  let A := (extent n p m:ℝ)^s
  let B := (3:ℝ)^m*(width m:ℝ)^s
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  by_cases h₀ : n = 0 ∨ p = 0
  · refine ⟨_,_,empty P m h₀,?_⟩
    calc
      _ ≤ 4*A := by
        have hni : 1 + (m:ℝ) ≤ extent n p m := by exact_mod_cast hen
        push_cast
        unfold A
        linarith
      _ ≤ F * (A+B) := mul_le_mul (by unfold F; linarith) (le_add_of_nonneg_right hB)
        hA hF.le
  · obtain ⟨q,w,hqw,hw⟩ := hq n p m
    have hb : Fintype.card (Box m) ≤ 4*width m := by rw [box_size]; unfold width; omega
    obtain ⟨f,t,hft,ht⟩ := hf (4*width m) (by unfold width; omega) _ _ hb hb
    refine ⟨_,_,assembled hqw hft (hP n p m (by omega) (by omega)),?_⟩
    rw [Nat.add_assoc,Nat.cast_add]
    have hs' := cost (m := m) _ _ hs.le ht
    change (_:ℝ) ≤ F*(A+B)
    rw [mul_add]
    exact add_le_add (hw.trans (mul_le_mul_of_nonneg_right (by unfold F; linarith) hA))
      (hs'.trans (mul_le_mul_of_nonneg_right (by change E ≤ F; unfold F; linarith) hB))

end Grid
end Rank2
