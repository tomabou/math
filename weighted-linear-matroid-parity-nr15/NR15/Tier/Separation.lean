import NR15.Tier.Paths
import Mathlib.Order.Interval.Finset.Nat

/-!
Packing bound from a connecting graph. Instead of constructing an
Euler tour, charge each separated label by the cuts of its distance
function. At most one half-radius ball contains any given endpoint.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence
open Finset
variable {I : Type} [DecidableEq I] {K x y z : Finset I}
  {S : Finset (Finset I)} {E : Wires I} {t : ℕ}

theorem distance_self (K x : Finset I) : distance K x x = 0 := by simp [distance,diff]

theorem distance_symm (K x y : Finset I) : distance K x y = distance K y x := by
  simp [distance,diff,ne_comm]

theorem distance_card (K x y : Finset I) : distance K x y ≤ K.card :=
  card_le_card (filter_subset _ _)

theorem distance_tri (K x y z : Finset I) :
    distance K x y ≤ distance K x z + distance K z y := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  obtain ⟨h,n⟩ := mem_filter.mp hi
  by_cases e : bits x i = bits z i
  · exact mem_union_right _ (mem_filter.mpr ⟨h,fun g => n (e.trans g)⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨h,e⟩)

def Separated (K : Finset I) (S : Finset (Finset I)) (t : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → t ≤ distance K x y

def nearby (K : Finset I) (t : ℕ) (x z : Finset I) := t - 2*distance K x z

theorem Separated.unique (h : Separated K S t)
    (s : x ∈ S) (p : 0 < nearby K t z x)
    (u : y ∈ S) (q : 0 < nearby K t z y) : x = y := by
  by_contra n
  have a := h x s y u n
  have b := distance_tri K x y z
  rw [distance_symm K x z] at b
  unfold nearby at *
  omega

theorem Separated.crossings (h : Separated K S t) (x y : Finset I) :
    ∑ z ∈ S, (nearby K t x z - nearby K t y z) ≤ 2*distance K x y := by
  by_cases any : ∃ z ∈ S, 0 < nearby K t x z
  · obtain ⟨z,hz,n⟩ := any
    rw [sum_eq_single_of_mem z hz]
    · have e := distance_tri K y z x
      rw [distance_symm K y x] at e
      unfold nearby
      omega
    · intro u hu ne
      have a : nearby K t x u = 0 :=
        Nat.eq_zero_of_not_pos (fun p => ne (h.unique hu p hz n))
      rw [a,Nat.zero_sub]
  · exact le_trans (le_of_eq (sum_eq_zero (fun z hz =>
      Nat.sub_eq_zero_of_le (Nat.le_trans
        (Nat.le_of_not_gt (fun q => any ⟨z,hz,q⟩)) (Nat.zero_le _))))) (Nat.zero_le _)

theorem Connects.cross {A : Set (Finset I)} (h : Connects E A) (a : x ∈ A)
    (b : y ∈ A) (f : Finset I → ℕ) :
    f x - f y ≤ ∑ e ∈ E, ((f e.1 - f e.2) + (f e.2 - f e.1)) := by
  let B (e : Finset I × Finset I) := Ico (f e.2) (f e.1) ∪ Ico (f e.1) (f e.2)
  have sub : Ico (f y) (f x) ⊆ E.biUnion B := by
    intro i hi
    obtain ⟨m,n⟩ := mem_Ico.mp hi
    by_contra seen
    have g : ∀ e ∈ E, decide (i < f e.1) = decide (i < f e.2) := by
      intro e he
      have u : i ∉ B e := fun q => seen (mem_biUnion.mpr ⟨e,he,q⟩)
      simp only [B,mem_union,mem_Ico] at u
      simp
      omega
    have e := h (fun z => decide (i < f z)) g _ a _ b
    simp [n,not_lt_of_ge m] at e
  rw [← Nat.card_Ico]
  refine (card_le_card sub).trans ((card_biUnion_le).trans (sum_le_sum ?_))
  intro e _
  simpa using card_union_le (Ico (f e.2) (f e.1)) (Ico (f e.1) (f e.2))

theorem packing {A : Set (Finset I)} (h : Connects E A)
    (u : ∀ z ∈ S, z ∈ A) (d : Separated K S t) (more : 1 < S.card) :
    S.card * t ≤ 4 * length K E := by
  have step (z : Finset I) (hz : z ∈ S) :
      t ≤ ∑ e ∈ E, ((nearby K t e.1 z - nearby K t e.2 z) +
        (nearby K t e.2 z - nearby K t e.1 z)) := by
    obtain ⟨y,hy,n⟩ := exists_mem_ne more z
    have eq : nearby K t y z = 0 := by
      unfold nearby
      have := d y hy z hz n
      omega
    have a : nearby K t z z = t := by simp [nearby,distance_self]
    simpa only [eq,a,Nat.sub_zero] using h.cross (u z hz) (u y hy) (fun v => nearby K t v z)
  have p := sum_le_sum step
  rw [sum_const,smul_eq_mul,sum_comm] at p
  rw [length,Finset.mul_sum]
  apply p.trans
  apply sum_le_sum
  intro e _
  rw [sum_add_distrib]
  have a := d.crossings e.1 e.2
  have b := d.crossings e.2 e.1
  rw [distance_symm K e.2 e.1] at b
  omega

end NR15.Tier.Incidence
