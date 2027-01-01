import Generic

/-! # Extraction of the four short words from vanishing transfers

Only univariate regularity and a third evaluation point are used.
-/

open Filter RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank
variable {I F : Type*} [Field F]

theorem third [Infinite F] : ∃ t : F, t ≠ 0 ∧ t ≠ 1 :=
  ((eventually_cofinite_ne _).and (eventually_cofinite_ne _)).exists

def axisX [DecidableEq I] (i : I) (t : F) : I → F := Pi.single i t

@[simp] theorem axisX_apply [DecidableEq I] (i : I) (t : F) (j : I) :
    axisX i t j = if j = i then t else 0 := Pi.single_apply _ _ _

theorem On.axis [DecidableEq I] {S : I → Prop} {i : I} (hi : S i) (t : F) :
    On S (axisX i t) := by
  intro j hj
  simp [show j ≠ i from fun e => hj (e.symm ▸ hi)]

theorem X_axis [DecidableEq I] (i : I) (t : F) (u : Space I F) :
    X (axisX i t) u = ins i (t • u i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

@[simp] theorem axisX_zero [DecidableEq I] (i : I) :
    axisX i (0 : F) = 0 := by
  funext j
  simp

theorem axisX_smul [DecidableEq I] (i : I) (t : F) :
    axisX i t = t • axisX i (1 : F) := by
  funext j
  by_cases h : j = i <;> simp [h]

namespace Net
variable {p : Net I F} {S : I → Prop} {x z : I → F}

def Jet (p : Net I F) (x : I → F) (v : Space I F) : Prop :=
  p.a v = 0 ∧ ∀ᶠ t : F in cofinite, p.a (p.R (t • x) (p.C v)) = 0

variable [Fintype I] [Infinite F]

theorem extract {u : Space I F}
    (zero : ∀ᶠ t : F in cofinite, p.a (p.R (t • x) u) = 0) :
    p.Jet x (X x u) := by
  have ok : p.OK (0 + (0 : F) • x) := by simp
  let g := fun t : F => p.a (X x u) + p.a (p.R (t • x) (p.C (X x u)))
  have linear : Line (0 : F) g := by
    have l := R_line ok
    simp only [zero_add] at l
    exact (Line.const _).add (Line.map p.a (l.apply (Line.const _)))
  have vanish : ∀ᶠ t in cofinite, g t = 0 := by
    filter_upwards [zero, (OK_line ok).1, eventually_cofinite_ne (0 : F)] with t ht hreg ne
    rw [zero_add] at hreg
    rw [R_more hreg, X_smul, LinearMap.smul_apply, map_smul, map_smul,
        ← smul_add, map_smul, map_add, smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left ne
  have a0 : p.a (X x u) = 0 := by simpa [g] using lineZero linear vanish
  refine ⟨a0, ?_⟩
  simpa only [g, a0, zero_add] using vanish

theorem jet (zero : ¬ p.N S) (on : On S x) : p.Jet x (X x p.b) := by
  apply extract
  have ok : p.OK (0 + (0 : F) • x) := by simp
  filter_upwards [(OK_line ok).1] with t ht
  rw [zero_add] at ht
  exact p.vanishes zero (on.smul _) ht

theorem Jet.next {v : Space I F} (h : p.Jet x v) : p.Jet x (X x (p.C v)) :=
  extract h.2

omit [Fintype I] [Infinite F] in
theorem move_zero_on (zero : ¬ p.N S) (sz : On S z) (ok : p.OK z) :
    ¬ (p.move z).N S := by
  rintro ⟨x,hx,ox,hn⟩
  have h := p.vanishes zero (sz.add hx) ((OK_move ok x).mp ox)
  rw [h_move ok ox, p.vanishes zero sz ok, zero_add] at h
  exact hn h

variable [DecidableEq I] {i j : I}

theorem singleton_tests (zero : ¬ p.N S) (hi : S i) :
    p.row i (p.b i) = 0 ∧ p.H i i = 0 := by
  have t := jet zero (On.axis hi (1 : F))
  have u := t.next
  simp only [X_axis, one_smul] at t u
  exact ⟨t.1,u.1⟩

theorem orthogonal (zero : ¬ p.N S) (sz : On S z) (ok : p.OK z) (hi : S i) :
    (p.move z).row i ((p.move z).b i) = 0 :=
  (singleton_tests (move_zero_on zero sz ok) hi).1

theorem skew (zero : ¬ p.N S) (hi : S i) (hj : S j) :
    p.H i j + p.H j i = 0 := by
  have t := (jet zero ((On.axis hi (1 : F)).add (On.axis hj 1))).next.1
  rw [X_add, LinearMap.add_apply, LinearMap.add_apply] at t
  simp only [X_axis, one_smul, map_add] at t
  have ti := (singleton_tests zero hi).2
  have tj := (singleton_tests zero hj).2
  simp only [H, row_apply, block_apply] at ti tj ⊢
  rwa [ti, tj, zero_add, add_zero] at t

def Frame (p : Net I F) (S : I → Prop) : Prop :=
  ∀ i, S i → p.b i = e F ∧ (∀ v, p.row i v = v.2) ∧ p.block i i = 0

omit [Fintype I] [Infinite F] in
theorem Frame.H_eq (fr : p.Frame S) (hi : S i) (hj : S j) :
    p.H i j = (p.block i j (e F)).2 := by
  rw [H,(fr i hi).2.1,(fr j hj).1]

omit [Fintype I] [Infinite F] in
theorem X_pair (i j : I) (t : F) (u : Space I F) :
    X (axisX i 1 + axisX j t) u = ins i (u i) + ins j (t • u j) := by
  rw [X_add,LinearMap.add_apply,X_axis,X_axis,one_smul]

omit [Fintype I] [Infinite F] in
theorem Frame.pair_step (fr : p.Frame S) (hi : S i) (hj : S j)
    (t : F) (u v : V F) :
    X (axisX i 1 + axisX j t) (p.C (ins i u + ins j v)) =
      ins i (p.block i j v) + ins j (t • p.block j i u) := by
  rw [X_pair,map_add,Pi.add_apply,Pi.add_apply,← block_apply,← block_apply,
      ← block_apply,← block_apply,(fr i hi).2.2,(fr j hj).2.2]
  simp

theorem Frame.cubic (fr : p.Frame S) (zero : ¬ p.N S) (hi : S i) (hj : S j)
    (t : F) (nt : t ≠ 0) :
    (p.block i j (p.block j i (e F))).2 +
      t * (p.block j i (p.block i j (e F))).2 = 0 := by
  have a := (jet zero ((On.axis hi (1 : F)).add (On.axis hj t))).next.next.1
  rw [X_pair i j t p.b,(fr i hi).1,(fr j hj).1,
    fr.pair_step hi hj,fr.pair_step hi hj,map_add,
    ← row_apply,← row_apply,(fr i hi).2.1,(fr j hj).2.1] at a
  simp only [map_smul,smulSecond,smul_eq_mul,← mul_add] at a
  exact (mul_eq_zero.mp a).resolve_left nt

theorem Frame.tests (fr : p.Frame S) (zero : ¬ p.N S) (hi : S i) (hj : S j) :
    WordTests (p.block i j) (p.block j i) := by
  have h := skew zero hi hj
  rw [fr.H_eq hi hj,fr.H_eq hj hi] at h
  have u := fr.cubic zero hi hj 1 one_ne_zero
  rw [one_mul] at u
  obtain ⟨t,nt,nt'⟩ := third (F := F)
  have v := fr.cubic zero hi hj t nt
  have r : (p.block j i (p.block i j (e F))).2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nt')
    linear_combination v - u
  rw [r, add_zero] at u
  refine ⟨h,u,r,?_⟩
  have a := (jet zero ((On.axis hi (1 : F)).add (On.axis hj 1))).next.next.next.1
  rw [X_pair i j 1 p.b,(fr i hi).1,(fr j hj).1,
    fr.pair_step hi hj,fr.pair_step hi hj,fr.pair_step hi hj,map_add,
    ← row_apply,← row_apply,(fr i hi).2.1,(fr j hj).2.1] at a
  simpa only [one_smul] using a

end Net
end SymbolicRank

