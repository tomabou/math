import Rank2.Forest.GridQuad

/-! In the ordinary branch −1 completes the triple. On rational inputs
only this branch can execute. The degree-two simulation is needed only
in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Extension Pencil Code Run Polynomial

variable {K : Type} [Field K] [DecidableEq K] {m n p w t : ℕ}
    {full : Bool} {P : Program n p m} {J : ℕ[X]}

def AutoWorks (full : Bool) (q : Auto n p m) (w : ℕ) (R : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K),
    let h := q.run (fun _ => 0) a
    Canonical full a h.val.1 h.val.2 ∧ h.work ≤ w) ∧
  (∀ a : Data n p m ℚ, let h := q.run bits a
    h.val.2 = -1 ∧ Valid full a (-1) h.val.1 ∧ h.work ≤ w ∧ h.peak ≤ R.eval (inputLength a))

def AutoSpeed (full : Bool) (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (R : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ),
    ∃ (q : Auto n p m) (w : ℕ), AutoWorks full q w R ∧
      (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(Assembly.exponent full ε))

def charTwo (n p m : ℕ) : Code (Data n p m) Flag :=
  .isZero (.op .add (.lit true) (.lit true))

def negative (n p m : ℕ) : Code (Data n p m) Scalar := .op .sub (.lit false) (.lit true)

def odd (P : Program n p m) : Auto n p m :=
  .pair (.seq (.pair .arg (negative n p m)) P) (negative n p m)

def combine (P : Program n p m) (q : Auto n p m) : Auto n p m :=
  .cond (charTwo n p m) q (odd P)

theorem charTwo_ok (g : Gauge K) (a : Data n p m K) :
    Meets ((charTwo n p m).run (height g) a) (decide ((1:K)+1 = 0)) 4 7 := by
  have hv : Meets ((.lit true : Code (Data n p m) Scalar).run (height g) a) 1 1 2 :=
    ⟨rfl,le_rfl,height_one g⟩
  have he := op_meets .add hv hv (by decide) (by decide) (height_add (height_one g) (height_one g))
  exact ⟨rfl,le_rfl,max_le he.2.2 (Nat.zero_le _)⟩

theorem negative_ok (g : Gauge K) (a : Data n p m K) :
    Meets ((negative n p m).run (height g) a) (-1) 3 7 := by
  have hu : Meets ((.lit false : Code (Data n p m) Scalar).run (height g) a) 0 1 2 :=
    ⟨rfl,le_rfl,height_zero g⟩
  have hv : Meets ((.lit true : Code (Data n p m) Scalar).run (height g) a) 1 1 2 :=
    ⟨rfl,le_rfl,height_one g⟩
  have he := op_meets .sub hu hv (by decide) (by decide) (height_sub (height_zero g) (height_one g))
  rw [Arith.eval,zero_sub] at he
  exact he

omit [DecidableEq K] in
theorem third_neg (h : (1:K)+1 ≠ 0) : Third (-1 : K) :=
  ⟨neg_ne_zero.mpr one_ne_zero,fun e => h (by nth_rw 1 [← e];simp)⟩

theorem odd_ok (g : Gauge K) (a : Data n p m K) (P : Program n p m) :
    let r := P.run (height g) (a,-1)
    Meets ((odd P).run (height g) a) (r.val,-1) (r.work+6) (max 7 r.peak) := by
  have he : Meets ((Code.arg : Code (Data n p m) _).run (height g) a) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  let r := P.run (height g) (a,-1)
  have hp : Meets (P.run (height g) (a,-1)) r.val r.work r.peak := ⟨rfl,le_rfl,le_rfl⟩
  have hn := negative_ok g a
  dsimp only
  exact (pair_meets (seq_meets (pair_meets he hn) hp) hn).weaken (by unfold r;omega)
    (by unfold r;omega)

def autoH (J : ℕ[X]) := J.comp (X + C 2) + C 7

theorem rational_ok (hP : Works full P w J) (q : Auto n p m) (a : Data n p m ℚ) :
    let h := (combine P q).run bits a
    h.val.2 = -1 ∧ Valid full a (-1) h.val.1 ∧ h.work ≤ w+11 ∧
      h.peak ≤ (autoH J).eval (inputLength a) := by
  have h₀ : (1:ℚ)+1 ≠ 0 := by norm_num
  obtain ⟨hv,hw,hh⟩ := hP.2 a (-1) (third_neg h₀)
  have ht := charTwo_ok rational a
  rw [decide_eq_false h₀] at ht
  have he := cond_meets (p := q) (q := odd P) ht (odd_ok rational a P)
  change Meets ((combine P q).run bits a) ((P.run bits (a,-1)).val,-1)
    (4+(1+((P.run bits (a,-1)).work+6))) (max 7 (max 7 (P.run bits (a,-1)).peak)) at he
  dsimp only
  rw [he.1]
  refine ⟨rfl,hv,he.2.1.trans (by omega),he.2.2.trans ?_⟩
  rw [show bits (-1) = 2 by decide] at hh
  simp only [autoH,eval_add,eval_comp,eval_X,eval_C]
  omega

end Rank2.Triple
