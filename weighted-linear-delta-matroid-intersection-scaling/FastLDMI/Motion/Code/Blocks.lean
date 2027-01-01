import FastLDMI.Motion.Code.Execute

/-! # Block-diagonal locality of a simultaneous scan -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Polar
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {B C : Matrix V V K} {g : V → I}

def LocalTo (g : V → I) (B : Matrix V V K) :=
  ∀ ⦃i j⦄, B i j ≠ 0 → g i = g j

namespace LocalTo

omit [Fintype V] [DecidableEq V] in
theorem zero (b : LocalTo g B) {i j : V} (n : g i ≠ g j) : B i j = 0 := by
  by_contra z; exact n (b z)

omit [Fintype V] in
theorem one (g : V → I) : LocalTo g (1 : Matrix V V K) := by
  intro i j h
  by_cases e : i = j
  · rw [e]
  exact (h (by simp [e])).elim

omit [Fintype V] [DecidableEq V] in
theorem add (b : LocalTo g B) (c : LocalTo g C) : LocalTo g (B + C) := by
  intro i j h
  by_contra n
  exact h (by rw [add_apply,b.zero n,c.zero n,add_zero])

omit [Fintype V] [DecidableEq V] in
theorem neg (b : LocalTo g B) : LocalTo g (-B) := by
  intro i j h
  exact b (neg_ne_zero.mp h)

omit [Fintype V] [DecidableEq V] in
theorem tr (b : LocalTo g B) : LocalTo g Bᵀ :=
  fun _ _ h => (b (show B _ _ ≠ 0 from h)).symm

omit [DecidableEq V] in
theorem mul (b : LocalTo g B) (c : LocalTo g C) : LocalTo g (B*C) := by
  intro i j h
  by_contra n
  refine h (sum_eq_zero fun k _ => ?_)
  by_contra u
  obtain ⟨v,w⟩ := mul_ne_zero_iff.mp u
  exact n ((b v).trans (c w))

theorem inv (b : LocalTo g B) : LocalTo g B⁻¹ := by
  classical
  intro i j h
  let q := fun k => if g i = g k then (1:ℤ) else 0
  have r : Respects q q B := fun {x y} u => by simp [q,b u]
  have p := r.inv rfl h
  by_contra n
  simp [q,n] at p

omit [Fintype V] [DecidableEq V] in
theorem map {F : Type} [Field F] (b : LocalTo g B) (f : K →+* F) : LocalTo g (B.map f) :=
  fun _ _ n => b (fun z => n (by rw [Matrix.map_apply,z,map_zero]))

end LocalTo
end FastLDMI.Polar
namespace FastLDMI.Star.System
open Polar
variable {V I F : Type} [Fintype V] [DecidableEq V] [Field F]
  {g : V → I} {S : System V F} {i j : V}

theorem by_hub (h : ∀ i, g (S.hub i) = g i) : LocalTo g S.L := by
  intro i j n
  by_contra z
  rw [System.L,pencil,Matrix.sum_apply] at n
  apply n; apply sum_eq_zero
  intro k _
  simp only [Matrix.smul_apply,smul_eq_mul,J,sub_apply,vecMulVec_apply,Star.delta]
  split_ifs <;> simp
  all_goals grind

theorem by_group (h : ∀ i, g (S.hub i) = g i) (b : LocalTo g S.B) : LocalTo g S.P := by
  have y : S.M = (1 - S.L * S.B)⁻¹ := (Matrix.inv_eq_right_inv S.left).symm
  rw [P,y,sub_eq_add_neg]
  exact b.mul ((LocalTo.one g).add (((by_hub h).mul b).neg)).inv

theorem local_dir (h : ∀ i, g (S.hub i) = g i) (z : S.r i j ≠ 0) : g i = g j := by
  by_contra n
  have a : i ≠ j := fun r => n (r ▸ rfl)
  have d : S.hub i ≠ j := fun r => n ((h i).symm.trans (congrArg g r))
  exact z (by simp [r,J_vec,a,d,Ne.symm a,Ne.symm d])

theorem local_bond (h : ∀ i, g (S.hub i) = g i) (b : LocalTo g S.B)
    (a : S.bond i j ≠ 0) : g i = g j := by
  by_contra n
  have u (k) (p : g i = g k) : (S.P *ᵥ S.r j) k = 0 := by
    apply sum_eq_zero
    intro l _
    by_contra t
    obtain ⟨x,y⟩ := mul_ne_zero_iff.mp t
    exact n (p.trans ((by_group h b x).trans (local_dir h y).symm))
  exact a (by rw [bond_eq,u i rfl,u _ (h i).symm,zero_mul,zero_mul,sub_zero])

theorem Near.local_map (n : S.Near i j)
    (h : ∀ i, g (S.hub i) = g i) (b : LocalTo g S.B) : g i = g j := by
  induction n with
  | star y => rw [← h _,y,h]
  | link e => exact local_bond h b e
  | trans _ _ x y => exact x.trans y

theorem Near.point (n : S.Near i j) (s : ∀ k, S.hub k = S.hub i → k = i) :
    i = j := by
  induction n with
  | star y => exact (s _ y.symm).symm
  | @link a b y =>
    have t : S.hub a = a := s _ (S.fixed _)
    exact (y (by rw [bond_eq,t,sub_self])).elim
  | trans _ _ x y =>
    obtain rfl := x s
    exact y s

end FastLDMI.Star.System
