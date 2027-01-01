import FastLDMI.Star.Tangent

/-!
# Components in the generic response

The relation keeps each star together. A nonzero alternating product
between two first responses joins their stars. A star whose hub has
vanishing input cannot have such a link.
-/

open Matrix LDMI Finset
open scoped Matrix
namespace FastLDMI.Star.System

variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {S : System V F} {i j k l : V} {u v : V → F}

def Hot (S : System V F) (i : V) := S.y (S.hub i) ≠ 0

inductive Near (S : System V F) : V → V → Prop
  | star {i j} (h : S.hub i = S.hub j) : Near S i j
  | link {i j} (e : S.bond i j ≠ 0) : Near S i j
  | trans {i j k} (e : Near S i j) (f : Near S j k) : Near S i k

def ratio (S : System V F) (u : V → F) (i : V) := u (S.hub i) / S.y (S.hub i)
def row (S : System V F) (u : V → F) :=
  (∀ i, u ⬝ᵥ S.r i = 0) ∧ (∀ i j, u ⬝ᵥ S.mix i j = 0)
def Z (S : System V F) (v : V → F) :=
  ∀ u, S.row u → u ⬝ᵥ v = 0

@[refl] theorem near_refl (i : V) : S.Near i i := .star rfl

theorem near_hub (S : System V F) (i : V) : S.Near i (S.hub i) := .star (S.fixed i).symm

@[symm] theorem Near.symm (h : S.Near i j) : S.Near j i := by
  induction h with
  | star h => exact .star h.symm
  | link e => exact .link (by rw [bond_skew]; exact neg_ne_zero.mpr e)
  | trans _ _ a b => exact b.trans a

theorem Near.left (h : S.Near i j) (k : V) : S.Near i k ↔ S.Near j k :=
  ⟨h.symm.trans, h.trans⟩

theorem Near.right (h : S.Near i j) (k : V) : S.Near k i ↔ S.Near k j :=
  ⟨fun a => a.trans h,fun a => a.trans h.symm⟩

theorem bond_eq (S : System V F) (i j : V) :
    S.bond i j = (S.P *ᵥ S.r j) i * S.y (S.hub i) -
      (S.P *ᵥ S.r j) (S.hub i) * S.y i := by
  rw [bond,dotProduct_comm,show S.r i = J F S.hub i *ᵥ S.y from rfl,J_dot]

theorem hot_bond (d : Parameters S) (h : S.bond i j ≠ 0) : S.Hot i := by
  intro z
  have e := congrFun (d.dy j) (S.hub i)
  rw [Differential.vec_apply,z,map_zero] at e
  apply h
  rw [bond_eq,z,← e,mul_zero,zero_mul,sub_zero]

theorem Near.hot (h : S.Near i j) (d : Parameters S) : S.Hot i ↔ S.Hot j := by
  induction h with
  | star h => simp only [Hot,h]
  | link e =>
    have g := hot_bond d e
    have f := hot_bond d (show S.bond _ _ ≠ 0 by rw [bond_skew]; exact neg_ne_zero.mpr e)
    exact iff_of_true g f
  | trans _ _ a b => exact a.trans b


theorem proportion (hot : S.Hot i) (e : u ⬝ᵥ S.r i = 0) :
    u i = S.ratio u i * S.y i := by
  rw [r,J_dot,sub_eq_zero] at e
  rw [ratio,div_mul_eq_mul_div,eq_div_iff hot]
  exact e

theorem ratio_hub (hot : S.Hot i) (u : V → F) :
    u (S.hub i) = S.ratio u i * S.y (S.hub i) := by
  rw [ratio,div_mul_cancel₀ _ hot]

theorem action (hot : S.Hot i) (e : u ⬝ᵥ S.r i = 0) (v : V → F) :
    u ⬝ᵥ J F S.hub i *ᵥ v = -(S.ratio u i * (S.r i ⬝ᵥ v)) := by
  rw [dotProduct_comm (S.r i),r,J_dot,J_dot,proportion hot e,ratio_hub hot u]
  ring

theorem direction (hot : S.Hot i) (e : u ⬝ᵥ S.r i = 0) :
    J F S.hub i *ᵥ u = S.ratio u i • S.r i := by
  rw [r,J_vec,J_vec,proportion hot e,ratio_hub hot u,smul_sub,smul_smul,smul_smul]

theorem row.ratio_eq (h : S.row u) (g : S.Near i j) (d : Parameters S) :
    S.ratio u i = S.ratio u j := by
  induction g with
  | star h => simp [ratio,h]
  | @link a b e =>
    have hot := hot_bond d e
    have hot' := ((Near.link e).hot d).mp hot
    have v := h.2 a b
    rw [mix,dotProduct_add,action hot (h.1 _),action hot' (h.1 _),
      ← bond,← bond,S.bond_skew b a] at v
    apply mul_right_cancel₀ e
    linear_combination -v
  | trans _ _ a b => exact a.trans b

theorem row.local (h : S.row u) (hot : S.Hot i) (g : S.Near i j)
    (d : Parameters S) : u j = S.ratio u i * S.y j := by
  rw [h.ratio_eq g d]
  exact proportion ((g.hot d).mp hot) (h.1 _)

theorem test_linear (d : Parameters S) (constant : ∀ i, (d.diff i).vec u = 0)
    (kill : u ⬝ᵥ S.w = 0) : S.row (S.Mᵀ *ᵥ u) := by
  constructor
  · intro i
    rw [mulVec_transpose,← dotProduct_mulVec]
    exact d.first constant kill i
  · intro i j
    rw [mulVec_transpose,← dotProduct_mulVec]
    exact d.second constant kill i j

theorem Z.lower (h : S.Z v) (d : Parameters S) (constant : ∀ i, (d.diff i).vec u = 0)
    (kill : u ⬝ᵥ S.w = 0) : u ⬝ᵥ S.M *ᵥ v = 0 := by
  have x := h _ (test_linear d constant kill)
  rwa [mulVec_transpose,← dotProduct_mulVec] at x

end FastLDMI.Star.System
