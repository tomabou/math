import Rank2.Internal.Slides

/-! Two open colors. A missing red edge means both blocks are
scalar. A missing blue edge means they are mutual adjoints. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open scoped Matrix

variable {m : ℕ} {K : Type} [Field K] {i j k r t : Fin m} {W Z : Cells m K}
    {x a b c : K} {M N D E : Mat2 K} {V : Set (Fin m)} {u v : Bool}

/-- True for the nonscalar color, false for the nonadjoint color. -/
def Color (W : Cells m K) (u : Bool) (i j : Fin m) :=
  if u then ¬ (Pure (W i j) ∧ Pure (W j i)) else W j i ≠ (W i j).adjugate

theorem Color.rev (h : Color W u i j) : Color W u j i := by
  cases u
  · exact fun he => h (by rw [he,adj_adj])
  · exact fun he => h he.symm

theorem color_symm (W : Cells m K) (u : Bool) (i j : Fin m) :
    Color W u i j ↔ Color W u j i := ⟨Color.rev,Color.rev⟩

theorem no_red (h : ¬Color W true i j) : Pure (W i j) ∧ Pure (W j i) := not_not.mp h
theorem no_blue (h : ¬Color W false i j) : W j i = (W i j).adjugate := not_not.mp h

theorem Color.nonscalar (h : Color W true i j) (hp : Proper (W i j) (W j i)) :
    ¬Pure (W i j) :=
  fun he => h ⟨he,hp.same he⟩

theorem Color.excludes (h : Color W u i j) (hp : Proper (W i j) (W j i)) :
    ¬Color W (!u) i j := by
  cases u
  · exact fun h' => h' (hp.blue h)
  · exact fun h' => h (hp.blue h')

theorem proper_iff : Proper (W i j) (W j i) ↔ ¬(Color W true i j ∧ Color W false i j) := by
  simp [Proper,Color]; tauto

theorem Color.unique (h : Color W u i j) (hp : Proper (W i j) (W j i))
    (g : Color W v i j) : v = u := by
  cases u <;> cases v <;> first | rfl | exact (h.excludes hp g).elim

theorem Color.left (h : Color W u i j) (e : Identical W i t j) : Color W u t j := by
  rw [Color,← e.1,← e.2]; exact h

theorem Color.right (h : Color W u i j) (e : Identical W j t i) : Color W u i t := by
  exact (h.rev.left e).rev

theorem red_cancel (hm : ¬ Pure M) (he : a • (1 : Mat2 K) + b • M = c • 1 + x • M) :
    a = c ∧ b = x := by
  have hp : Pure ((b-x) • M) := by
    refine ⟨c-a,?_⟩
    rw [sub_smul,sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm]; exact he)
  have hb : b = x := by
    by_contra hn
    exact hm (hp.cancel (sub_ne_zero.mpr hn))
  rw [hb] at he
  have ha := congrArg diag (add_right_cancel he)
  exact ⟨by simpa [diag] using ha,hb⟩

theorem tilt_scalar (a x : K) : tilt x (a • (1 : Mat2 K)) = (1+x*a) • 1 := by
  rw [tilt,smul_smul,add_smul,one_smul]

theorem red_push (hm : ¬ Pure M) (ha : Pure D) (hb : Pure E) (hn : Pure N)
    (he : tilt x M * N * tilt x E = D + x • (M*E)) (hx : x ≠ 0) : D = E := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := hn
  rw [tilt_scalar,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_one,
    Matrix.mul_smul,Matrix.mul_one,tilt,smul_add,smul_add,smul_smul,smul_smul,
    smul_smul,smul_smul] at he
  obtain ⟨h₁,h₂⟩ := red_cancel hm he
  have he' : x*a = x*b := by rw [mul_comm x a,← h₁]; exact h₂
  rw [mul_left_cancel₀ hx he']

theorem red_push_rev (hm : ¬ Pure M) (ha : Pure D) (hb : Pure E) (hn : Pure N)
    (he : tilt x E * N * tilt x M = D + x • (E*M)) (hx : x ≠ 0) : D = E := by
  have hs : Pure (tilt x E) := pure_one.add (hb.scale _)
  rw [Matrix.mul_assoc,hs.comm,hn.comm,ha.eq,← ha.eq,hb.comm] at he
  exact red_push hm ha hb hn he hx

theorem adj_linear (M N : Mat2 K) (x : K) :
    (M + x • N).adjugate = M.adjugate + x • N.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two,add_comm]

theorem adj_tilt (M : Mat2 K) (x : K) :
    (tilt x M).adjugate = tilt x M.adjugate := by
  rw [tilt,adj_linear,Matrix.adjugate_one]; rfl

theorem blue_push (ha : a ≠ b) (hx : x ≠ 0)
    (he : tilt x M * E * tilt x (a • 1) = N + x • (M*(a • 1)))
    (hf : tilt x (b • 1) * E.adjugate * tilt x M.adjugate =
      N.adjugate + x • ((b • 1)*M.adjugate)) : N = M := by
  have hg := congrArg Matrix.adjugate hf
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,adj_tilt,adj_tilt,
    adj_adj,adj_adj,adj_scalar,adj_linear,adj_adj,Matrix.adjugate_mul_distrib,adj_adj,
    adj_scalar,← Matrix.mul_assoc] at hg
  rw [tilt_scalar,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_one,smul_smul] at he hg
  have hne : x*a - x*b ≠ 0 := sub_ne_zero.mpr fun h => ha (mul_left_cancel₀ hx h)
  apply smul_right_injective (Mat2 K) hne
  calc
    _ = (1+x*a) • (N + (x*b) • M) - (1+x*b) • (N + (x*a) • M) + (x*a-x*b) • M := by module
    _ = _ := by rw [← he,← hg,smul_comm (1+x*a) (1+x*b),sub_self,zero_add]

end Rank2.Internal.Star
