import Rank2.Forest.PrimalWork

/-! Time bound for the last pivot and the assembly of the worker. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Assembly Elim

variable {n p m w w' i j t v : ℕ} {s δ : ℝ}

theorem tools (hs : 2 < s) (hm : MM.Speed 1 1 1 s) :
    ∃ (E F : ℕ) (D : ℝ), 0 < D ∧ ∀ n p m : ℕ, ∃ (T : Tools n p m) (i j : ℕ),
      T.Fits i j E F ∧
      ((m*14 + finalW (2*extent n p m) i j : ℕ):ℝ) ≤ D*(extent n p m:ℝ)^s := by
  obtain ⟨C,w,hw,hw'⟩ := table hm
  obtain ⟨G,D,t,hd,ht,ht'⟩ := gauss_table (speed_of_square hs hm)
  refine ⟨C,G,(164+2*C+D)*(2:ℝ)^s,by positivity,?_⟩
  intro n p m
  let N := 2*extent n p m
  have hn : 0 < N := by unfold N extent; omega
  have hi : Fintype.card (Fin n) ≤ N := by simp [N,extent];omega
  have hj : Fintype.card (Fin p) ≤ N := by simp [N,extent];omega
  have hl : Fintype.card (Line m) ≤ N := by simp [N,extent];omega
  obtain ⟨u,hu⟩ := hw N hn _ _ _ hi hl hl
  obtain ⟨v,hv⟩ := hw N hn _ _ _ hi hj hl
  obtain ⟨g,hg⟩ := ht N hn _ _ hi hj
  refine ⟨⟨u,v,g⟩,w N,t N,⟨hn,hi,hj,hl,hu,hv,hg⟩,?_⟩
  have hpow : (N:ℝ)^s = (2:ℝ)^s * (extent n p m : ℝ)^s := by
    unfold N
    push_cast
    exact Real.mul_rpow (by norm_num) (by positivity)
  have h₀ : (m:ℝ) ≤ (N:ℝ)*N := by
    exact_mod_cast (show m ≤ N*N from (show m ≤ N by unfold N extent; omega).trans
      (Nat.le_mul_of_pos_left _ hn))
  change ((m*14+finalW N (w N) (t N) : ℕ):ℝ) ≤ _
  unfold finalW
  rw [mul_assoc (164 + _ + _) _ _, ← hpow]
  push_cast
  linarith [hw' N,ht' N,square_le hn hs.le]

def workC (U A B V D : ℝ) := U + answerC A B V + D

theorem work_budget (full : Bool) {U A B V D : ℝ} (hδ : 0 < δ)
    (hU : 0 < U) (hA : 0 < A) (hB : 0 < B) (hV : 0 < V) (hD : 0 < D)
    (ht : (t:ℝ) ≤ U*(extent n p m:ℝ)^(9/4+δ))
    (hw : (w:ℝ) ≤ A*(width m:ℝ)^(599/200+δ))
    (hw' : (w':ℝ) ≤ B*(width m:ℝ)^(5/2+δ))
    (hv : (v:ℝ) ≤ V*(width m:ℝ)^(9/4+δ))
    (hd : ((m*14 + finalW (2*extent n p m) i j : ℕ):ℝ) ≤ D*(extent n p m:ℝ)^(9/4+δ)) :
    (workW full n p m t w w' v i j:ℝ) ≤
      workC U A B V D*((extent n p m:ℝ)^(9/4+δ)+(width m:ℝ)^(exponent full δ)) := by
  have ha : (answerW full m w w' v : ℝ) ≤ answerC A B V * (width m:ℝ)^(exponent full δ) :=
    answer_budget hδ hA hB hV hw hw' hv full
  have hu := mul_nonneg (show 0 ≤ answerC A B V by unfold answerC;positivity)
      (show 0 ≤ (extent n p m:ℝ)^(9/4+δ) by positivity)
  have hz := mul_nonneg (show 0 ≤ U+D by positivity) (show 0 ≤ (width m:ℝ)^(exponent full δ) by positivity)
  unfold workW seekW workC
  push_cast at hd ⊢
  linarith only [ht,ha,hd,hu,hz]

end Rank2.Primal

