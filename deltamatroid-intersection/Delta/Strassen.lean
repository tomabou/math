module

public import Delta.Main

/-!
Optional concrete subcubic instance. Seven products, scalar block
additions, exact recurrence, padding and all output writes are derived
in the primitive language. This file is downstream of the main proof.
-/
@[expose] public section

namespace Delta
namespace Strassen
open Matrix View
noncomputable section

variable {F X : Type*} [Field F] {Γ : View X F} {k h : ℕ}
    {A B C D E G H J : X → Sq F k}

private theorem add (a : Γ.Mat A) (b : Γ.Mat B) : BuildMat raw Γ (k*k) (A+B) := by
  simpa only [Fintype.card_fin,mul_one] using
    (matrix (A := A+B) (r := raw) (fun i j => (a i j).plus (b i j)))

private theorem sub (a : Γ.Mat A) (b : Γ.Mat B) : BuildMat raw Γ (k*k) (A-B) := by
  change BuildMat raw Γ (k*k) fun w => A w - B w
  simpa only [Fintype.card_fin,mul_one] using (subMat (r := raw) a b)

private def combine (m : Fin 7 → Sq F k) :=
  fromBlocks (m 0+m 3-m 4+m 6) (m 2+m 4) (m 1+m 3) (m 0-m 1+m 2+m 5)

private theorem assemble (m : Fin 7 → X → Sq F k) (hm : ∀ i, Γ.Mat (m i)) :
    BuildMat raw Γ ((k+k)*(k+k)*3) fun w => combine (fun i => m i w) := by
  have h : (k+k)*(k+k)*3 = Fintype.card (Fin k ⊕ Fin k)*Fintype.card (Fin k ⊕ Fin k)*3 :=
    by simp
  rw [h]
  apply matrix
  rintro (i|i) (j|j)
  · exact (((hm 0 i j).plus (hm 3 i j)).minus
      ((hm 4 i j).build (n := 0))).plus ((hm 6 i j).build (n := 0))
  · exact ((hm 2 i j).plus (hm 4 i j)).weaken (by decide)
  · exact ((hm 1 i j).plus (hm 3 i j)).weaken (by decide)
  · exact (((hm 0 i j).minus (hm 1 i j)).plus
      ((hm 2 i j).build (n := 0))).plus ((hm 5 i j).build (n := 0))

private theorem step {c : ℕ}
    (rec : ∀ (Δ : View X F) (U V : X → Sq F k), Δ.Mat U → Δ.Mat V →
      BuildMat raw Δ c fun w => U w * V w)
    (a : Γ.Mat A) (b : Γ.Mat B) (d : Γ.Mat C) (e : Γ.Mat D)
    (g : Γ.Mat E) (p : Γ.Mat G) (q : Γ.Mat H) (v : Γ.Mat J) :
    BuildMat raw Γ (7*(k*k+k*k+c)+(k+k)*(k+k)*3) fun w =>
      fromBlocks (A w) (B w) (C w) (D w) * fromBlocks (E w) (G w) (H w) (J w) := by
  let L : Fin 7 → X → Sq F k := ![A+D,C+D,A,D,A+B,C-A,B-D]
  let R : Fin 7 → X → Sq F k := ![E+J,E,G-J,H-E,J,E+G,H+J]
  have hl (i) : BuildMat raw Γ (k*k) (L i) := by
    fin_cases i
    · exact add a e
    · exact add d e
    · exact a.build
    · exact e.build
    · exact add a b
    · exact sub d a
    · exact sub b e
  have hr (i) : BuildMat raw Γ (k*k) (R i) := by
    fin_cases i
    · exact add g v
    · exact g.build
    · exact sub p v
    · exact sub q g
    · exact v.build
    · exact add g p
    · exact add q v
  let M := fun i w => L i w * R i w
  have hm (i) : BuildMat raw Γ (k*k+k*k+c) (M i) := by
    refine ((hl i).both (hr i) (fun _ _ d h => h.mono d) (fun _ _ d h => h.mono d)).bind ?_
    exact fun Δ _ hh => rec Δ _ _ hh.1 hh.2
  have z := Plan.uniform (P := fun i Δ => Δ.Mat (M i)) (fun _ _ _ d h => h.mono d) hm
  rw [Fintype.card_fin] at z
  refine z.bind fun Δ _ hh => (assemble M hh).congr ?_
  intro w _
  rw [fromBlocks_multiply]
  unfold combine
  congr 1 <;> simp [M,L,R,add_mul,mul_add,sub_mul,mul_sub] <;> abel

def work : ℕ → ℕ
  | 0 => 2
  | h+1 =>
      let k := 2^h
      7*(k*k+k*k+work h)+(k+k)*(k+k)*3

/-- Cancellation of the quadratic toll against the next level's slack. -/
theorem work_bound (h : ℕ) : work h + 9*4^h ≤ 11*7^h := by
  induction h with
  | zero => norm_num [work]
  | succ h ih =>
    have hh : (4:ℕ)^h = (2^h)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    rw [work,pow_succ,pow_succ]
    dsimp only
    rw [hh] at ih ⊢
    linarith only [ih,Nat.zero_le ((2^h)^2)]

theorem product {I : Type} [Fintype I] {U V : X → Matrix I I F}
    (ha : Γ.Mat U) (hb : Γ.Mat V) (hi : Fintype.card I ≤ 2^h) :
    BuildMat raw Γ (work h) fun w => U w * V w := by
  induction h generalizing I Γ with
  | zero =>
    refine (school ha hb).weaken ?_
    rw [pow_zero] at hi
    calc
      _ ≤ 1*1*(1*2) := by gcongr
      _ = work 0 := rfl
  | succ h ih =>
    let k := 2^h
    let B := Fin k ⊕ Fin k
    have hj : Fintype.card I ≤ Fintype.card B := by
      simpa only [B,k,Fintype.card_sum,Fintype.card_fin,← mul_two,← pow_succ] using hi
    obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hj
    let L := fun w => pad i i (U w)
    let R := fun w => pad i i (V w)
    have a : Γ.Mat L := ha.pad i i
    have b : Γ.Mat R := hb.pad i i
    have z := step (k := k) (c := work h)
      (fun Δ A B ha hb => ih ha hb (by simp [k]))
      (a.sub Sum.inl Sum.inl) (a.sub Sum.inl Sum.inr)
      (a.sub Sum.inr Sum.inl) (a.sub Sum.inr Sum.inr)
      (b.sub Sum.inl Sum.inl) (b.sub Sum.inl Sum.inr)
      (b.sub Sum.inr Sum.inl) (b.sub Sum.inr Sum.inr)
    refine z.post ?_
    intro Δ _ hh j l
    refine (hh (i j) (i l)).congr fun w _ => ?_
    change (fromBlocks (L w).toBlocks₁₁ (L w).toBlocks₁₂ (L w).toBlocks₂₁ (L w).toBlocks₂₂ *
      fromBlocks (R w).toBlocks₁₁ (R w).toBlocks₁₂ (R w).toBlocks₂₁ (R w).toBlocks₂₂)
        (i j) (i l) = _
    rw [fromBlocks_toBlocks,fromBlocks_toBlocks]
    exact pad_product _ _ _ _ _ _ _

def exponent : ℝ := Real.log 7 / Real.log 2

theorem two_pow : (2:ℝ)^exponent = 7 := by
  rw [Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ)),exponent,
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',Real.exp_log (by norm_num)]

theorem exponent_bounds : 2 ≤ exponent ∧ exponent < 3 := by
  rw [← Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2),
    ← Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2),two_pow,Real.rpow_two,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num

private theorem work_real (b : ℕ) (hb : 0 < b) :
    (work (Nat.clog 2 b):ℝ) ≤ 77 * (b:ℝ)^exponent := by
  let h := Nat.clog 2 b
  have hi : (2:ℝ)^h ≤ 2*b := by
    have le : 2^h ≤ 2*b := by
      by_cases h1 : b = 1
      · simp [h,h1]
      have g : 0 < h := Nat.clog_pos (by decide) (by omega)
      have a : 2^h.pred < b := Nat.pow_pred_clog_lt_self 2 (by omega)
      rw [← Nat.succ_pred_eq_of_pos g,pow_succ]
      omega
    exact_mod_cast le
  have hw : work h ≤ 11*7^h := (Nat.le_add_right _ _).trans (work_bound h)
  calc
    _ ≤ 11*(7:ℝ)^h := by exact_mod_cast hw
    _ = 11*((2:ℝ)^h)^exponent := by
      rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ)),mul_comm (h:ℝ),
        Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ)),two_pow]
    _ ≤ 11*(2*(b:ℝ))^exponent := by
      have : 0 ≤ exponent := le_trans (by norm_num) exponent_bounds.1
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity),two_pow]
      ring

theorem program (F : Type*) [Field F] [DecidableEq F] : MulProgram F exponent 387 := by
  have mult : SquareTime F exponent 77 := by
    intro b hb
    let input := sqInput (F := F) (b := b)
    let Γ := Plan.initial input
    refine ⟨_,work_real b hb,?_⟩
    exact product (Γ := Γ) (fun i j => Γ.read ⟨(true,i,j),rfl⟩)
      (fun i j => Γ.read ⟨(false,i,j),rfl⟩)
      (by rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) _)
  convert mult.concrete exponent_bounds.1 using 1
  norm_num

end
end Strassen

/-- Closed subcubic instantiation with ω = log₂ 7 for every input field. -/
theorem strassen_delta_intersection (E : Type) [Fintype E] [DecidableEq E]
    (F : Type*) [Field F] [DecidableEq F] {c : ℝ} (hc : 0 < c) :
    let N := Fintype.card E
    ∃ M : Machine E (width N) (repeats N c), ∀ I : Input E F,
      Solves M I c (bound Strassen.exponent 387 ⌈c⌉₊ N I.size) :=
  weighted_delta_intersection E F Strassen.exponent_bounds.1 (by norm_num) (Strassen.program F) hc

end Delta
