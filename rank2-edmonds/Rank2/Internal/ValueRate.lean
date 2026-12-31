import Rank2.Internal.ValueDecoder

/-! The extra materialization is quadratic. The determinant is computed at
side at most twice the original extent. Its intermediate-height polynomial
is valid in the very same run as the recovery bound. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Pencil Exponent Code Run Polynomial

variable {n p m w v G : ℕ} {A B ε : ℝ}

def base (n p m : ℕ) := 2*extent n p m

def premium (A B ε : ℝ) := A*scale ε + 211 + B*(2:ℝ)^(9/4+ε)

theorem rate (he : 0 < ε) (ha : 0 < A)
    (hw : (w:ℝ) ≤ A * price (side n m) (side p m) m ε)
    (hv : (v:ℝ) ≤ B * (base n p m:ℝ)^(9/4+ε)) :
    ((time n p m w v + 1:ℕ):ℝ) ≤ premium A B ε * price n p m ε := by
  have hu := budget he ha hw
  have h₁ : buildW n p m + 1 ≤ 106*(extent n p m)^2 := by
    have h := overhead n p m 0
    unfold againW at h
    have ht : 1 ≤ (extent n p m)^2 := by unfold extent; exact Nat.one_le_pow _ _ (by omega)
    omega
  have h₂ : (buildW n p m:ℝ)+1 ≤ 106*(extent n p m:ℝ)^2 := by exact_mod_cast h₁
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (covered n p m he) (by norm_num))
  have h₄ : (base n p m:ℝ)^(9/4+ε) = (2:ℝ)^(9/4+ε)*(extent n p m:ℝ)^(9/4+ε) := by
    rw [base,Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity)]
  rw [h₄] at hv
  have hb : 0 ≤ B := by
    by_contra! hx
    have hz : 0 < (extent n p m:ℝ) := by unfold extent; positivity
    exact not_lt_of_ge ((Nat.cast_nonneg v).trans hv) (mul_neg_of_neg_of_pos hx (by positivity))
  have h₅ : (v:ℝ) ≤ (B*(2:ℝ)^(9/4+ε))*price n p m ε := by
    rw [← mul_assoc] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (by positivity))
  unfold time premium
  push_cast
  linarith

def cap (n p m G b : ℕ) :=
  Elim.limit (4*base n p m) (b+5) (G*(4*base n p m))

theorem polynomial_bound (G : ℕ) (P : ℕ[X]) :
    ∃ Q : ℕ[X], ∀ {n p m : ℕ}, 0 < n → 0 < p → ∀ a : Data n p m ℚ,
      ∀ y : Primal.Report n p m,
      inputLength a + 5 + P.eval (inputLength (input a y)) + cap n p m G (inputLength a) ≤
        Q.eval (inputLength a) := by
  let L := fun x : NonemptyInput => inputLength x.a
  have h := fun x : NonemptyInput => dims_le x.a x.hn x.hp
  have hn : Poly L NonemptyInput.n := Poly.basic fun x => (h x).1
  have hp : Poly L NonemptyInput.p := Poly.basic fun x => (h x).2.1
  have hm : Poly L NonemptyInput.m := Poly.basic fun x => (h x).2.2
  have hl : Poly L L := Poly.basic fun _ => le_rfl
  have ht := (Poly.const L 4).mul ((Poly.const L 2).mul
    ((((Poly.const L 1).add hn).add hp).add hm))
  obtain ⟨T,hT⟩ := ht.gauss (hl.add (Poly.const L 5)) ((Poly.const L G).mul ht)
  obtain ⟨Q,hQ⟩ := Exponent.polynomial T P
  exact ⟨Q,fun {n p m} hn hp a y => (Nat.add_comm _ _).le.trans
    ((Nat.add_le_add_right (hT ⟨n,p,m,a,hn,hp⟩) _).trans (hQ hn hp a y))⟩

def Correct (f : Decoder n p m) (w : ℕ) (Q : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] {a : Data n p m K}
    {y : Primal.Report n p m}, Primal.Recorded a y →
      ∃ h, Finishes a y (f.run (fun _ => 0) (a,y)) w h) ∧
  ∀ {a : Data n p m ℚ} {y : Primal.Report n p m}, Primal.Recorded a y →
    Finishes a y (f.run bits (a,y)) w (Q.eval (inputLength a))

theorem decoded (G : ℕ) (P : ℕ[X]) : ∃ Q : ℕ[X], ∀ {n p m w v : ℕ}
    {q : Solver (side n m) (side p m) m} {d : Numerical (Dim n m) (Dim p m)},
    Assembly.Works true q w P →
    Evaluates d v (4*base n p m) (G*(4*base n p m)) →
    ∃ f : Decoder n p m, Correct f (time n p m w v + 1) Q := by
  obtain ⟨Q,hQ⟩ := polynomial_bound G P
  refine ⟨Q + C 2,?_⟩
  intro n p m w v q d hq hd
  by_cases h : 0 < n ∧ 0 < p
  · refine ⟨rerun q d,?_,?_⟩
    · intro K _ _ a y hy
      have ha : InputBound none 0 a :=
        ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
      obtain ⟨_,hw,ho⟩ := hq.1 K (input a y)
      obtain ⟨x,c,hc,hw'⟩ := rerun_ok hd ha hy (ho rfl).1 hw le_rfl
      exact ⟨_,x,c,hc,hw'.weaken (Nat.le_succ _) le_rfl⟩
    · intro a y hy
      obtain ⟨_,hw,hb,ho⟩ := hq.2 (input a y)
      obtain ⟨x,c,hc,hw'⟩ := rerun_ok hd (input_small a) hy (ho rfl).1 hw hb
      refine ⟨x,c,hc,hw'.weaken (Nat.le_succ _) ?_⟩
      rw [eval_add]
      exact (hQ h.1 h.2 a y).trans (Nat.le_add_right ..)
  · have hw : m*3+1 ≤ time n p m w v + 1 := by unfold time againW; omega
    refine ⟨empty n p m,?_,?_⟩
    · intro K _ _ a y hy
      obtain ⟨x,c,hc,hh⟩ := empty_ok none hy h
      exact ⟨_,x,c,hc,hh.weaken hw le_rfl⟩
    · intro a y hy
      obtain ⟨x,c,hc,hh⟩ := empty_ok rational hy h
      exact ⟨x,c,hc,hh.weaken hw (by rw [eval_add,eval_C]; omega)⟩

end Rank2.Value
