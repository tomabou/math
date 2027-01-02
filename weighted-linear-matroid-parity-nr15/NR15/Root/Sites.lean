import NR15.Root.Prune

/-! Use surplus over degree as the first numerical test. This creates
enough slack to omit heavy positions in rule 3 without weakening the
7/8 factor in NR53.Snapshot.Action.shrink. -/
set_option autoImplicit false
namespace NR15.Root.Sites
open NR53 Finset
variable {v t h : ℕ} {x : NR53.Sites v} {mass : Fin v → ℕ}

def common (x : NR53.Sites v) (t : ℕ) := t ≤ 8 * ∑ k, x.excess k
instance : Decidable (common x t) := by unfold common; infer_instance

def light (x : NR53.Sites v) (mass : Fin v → ℕ) (h : ℕ) (k : Fin v) :=
  if mass k ≤ h then x.balanced k else 0

def choose (x : NR53.Sites v) (t : ℕ) (mass : Fin v → ℕ) (h : ℕ) :=
  x.group (if common x t then x.excess else light x mass h)

theorem color {i j : Fin v} (a : i ∈ choose x t mass h) (b : j ∈ choose x t mass h) :
    x.color i = x.color j :=
  ((NR53.Sites.in_group _ _ _).mp a).1.trans ((NR53.Sites.in_group _ _ _).mp b).1.symm

theorem ordinary (a : common x t) (mass : Fin v → ℕ) (h : ℕ) :
    t ≤ 16*∑ i ∈ choose x t mass h, x.excess i ∧
      ∀ i ∈ choose x t mass h, x.deg i < x.load i := by
  rw [choose,ite_eq_left a]
  have := x.double_group x.excess
  unfold common at a
  refine ⟨by omega,?_⟩
  intro i hi
  have u := ((NR53.Sites.in_group _ _ _).mp hi).2
  unfold NR53.Sites.excess at u
  omega

theorem sparse (red : x.Reduced t) (a : ¬common x t) :
    7*t < 16*v ∧ 5*v < 14*∑ i, x.balanced i := by
  have bound (i : Fin v) : 2*x.surplus i ≤ x.excess i := by
    have := red.parity i
    unfold NR53.Sites.surplus NR53.Sites.excess
    split <;> omega
  have s := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [← mul_sum] at s
  have := red.dense
  have := red.vertices
  have := red.active
  unfold common at a
  have := red.many (by omega)
  omega

theorem excluded (x : NR53.Sites v) (mass : Fin v → ℕ) (h : ℕ) :
    (∑ i, x.balanced i)*h ≤ (∑ i, light x mass h i)*h + ∑ i, mass i := by
  rw [sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold light NR53.Sites.balanced
  split_ifs <;> simp; omega

theorem special (red : x.Reduced t) (a : ¬common x t)
    (small : 32*(∑ i, mass i) ≤ t*h) :
    v ≤ 8*(choose x t mass h).card ∧
      ∀ i ∈ choose x t mass h, mass i ≤ h ∧ x.deg i ≤ 2 ∧ x.deg i = x.load i := by
  rw [choose,ite_eq_right a]
  have good (i) (hi : i ∈ x.group (light x mass h)) :
      mass i ≤ h ∧ x.deg i ≤ 2 ∧ x.deg i = x.load i := by
    have u := ((NR53.Sites.in_group _ _ _).mp hi).2
    unfold light NR53.Sites.balanced at u
    split_ifs at u <;> omega
  refine ⟨?_,good⟩
  have eq : ∑ i ∈ x.group (light x mass h), light x mass h i =
      (x.group (light x mass h)).card := by
    calc
      _ = ∑ _ ∈ x.group (light x mass h), 1 := sum_congr rfl (fun i hi => by
        obtain ⟨l,b⟩ := good i hi
        exact (ite_eq_left l).trans (ite_eq_left b))
      _ = _ := by simp
  have both := x.double_group (light x mass h)
  rw [eq] at both
  obtain ⟨lt,balanced⟩ := sparse red a
  have need : v ≤ 4 * ∑ i, light x mass h i := by
    by_cases z : h = 0
    · subst h
      simp at small
      have m (i) : mass i = 0 := small i
      simp [light,m]
      omega
    have le := excluded x mass h
    have t' := Nat.mul_le_mul_right h lt.le
    have b' := Nat.mul_lt_mul_of_pos_right balanced (Nat.pos_of_ne_zero z)
    rw [mul_assoc,mul_assoc] at t' b'
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero z)
    rw [mul_assoc]
    omega
  omega

end NR15.Root.Sites
