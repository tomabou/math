import GMP.Time.Search.Carve
import GMP.Time.Search.QueueSort

/-!
# Exact two-thirds bound at the two selected order statistics

Multiplicity is preserved. Only strict inequalities against the
selected keys enter the bounds, so equality classes need no special
rank assignment and no error term is required.
-/

namespace GMP.Search.Parcel

open GMP.Cluster hiding Shape
open GMP.Search.Geometry
open scoped Classical

noncomputable def mass (R : Region) (T : Multiset ℕ) := (T.filter R).card

variable {R A B : Region} {T : Multiset ℕ} {s : Store} {e f i j : ℕ} {p : Shape}
    {xs : List ℕ}

theorem mass_zero (h : ∀ e ∈ T, ¬ R e) : mass R T = 0 := by
  rw [mass,Multiset.filter_eq_nil.mpr h,Multiset.card_zero]

theorem mass_le (R : Region) (T : Multiset ℕ) : mass R T ≤ T.card :=
  Multiset.card_le_card (Multiset.filter_le R T)

theorem mass_cons (R : Region) (x : ℕ) (T : Multiset ℕ) :
    mass R (x ::ₘ T) = (if R x then 1 else 0) + mass R T := by
  by_cases h : R x
  · simp [mass,Multiset.filter_cons_of_pos,h,add_comm]
  simp [mass,Multiset.filter_cons_of_neg,h]

theorem mass_add (R : Region) (S T : Multiset ℕ) :
    mass R (S+T) = mass R S + mass R T := by
  simp only [mass,Multiset.filter_add,Multiset.card_add]

theorem mass_union (h : ∀ x, R x → A x ∨ B x) (T : Multiset ℕ) :
    mass R T ≤ mass A T + mass B T := by
  induction T using Multiset.induction_on with
  | empty => simp [mass]
  | @cons x t ih =>
    rw [mass_cons,mass_cons,mass_cons]
    by_cases hit : R x
    · rw [ite_eq_left hit]
      rcases h _ hit with a|b
      · rw [ite_eq_left a]; split <;> omega
      rw [ite_eq_left b]; split <;> omega
    rw [ite_eq_right hit]
    split_ifs <;> omega

theorem monotone (ord : xs.Pairwise (· ≤ ·)) (hi : i < xs.length) (hj : j < xs.length)
    (ij : i ≤ j) : xs[i] ≤ xs[j] := by
  rcases ij.eq_or_lt with rfl|lt
  · exact le_refl _
  exact List.pairwise_iff_getElem.mp ord i j hi hj lt

theorem below_rank (ord : xs.Pairwise (· ≤ ·)) (hi : i < xs.length)
    (cut : ∀ x, R x → x < xs[i]) : mass R ↑xs ≤ i := by
  have rem : mass R ↑(xs.drop i) = 0 := by
    apply mass_zero
    intro x hx yes
    obtain ⟨u,hu,rfl⟩ := List.mem_drop_iff_getElem.mp (Multiset.mem_coe.mp hx)
    exact (cut _ yes).not_ge (monotone ord hi (by omega) (by omega))
  have eq : (↑xs : Multiset ℕ) = ↑(xs.take i)+↑(xs.drop i) := by
    rw [Multiset.coe_add,List.take_append_drop]
  rw [eq,mass_add,rem,add_zero]
  exact (mass_le _ _).trans (by simp)

theorem above_rank (ord : xs.Pairwise (· ≤ ·)) (hi : i < xs.length)
    (cut : ∀ x, R x → xs[i] < x) : mass R ↑xs ≤ xs.length-(i+1) := by
  have pre : mass R ↑(xs.take (i+1)) = 0 := by
    apply mass_zero
    intro x hx yes
    obtain ⟨u,hu,rfl⟩ := List.mem_take_iff_getElem.mp (Multiset.mem_coe.mp hx)
    exact (cut _ yes).not_ge (monotone ord (by omega) hi (by omega))
  have eq : (↑xs : Multiset ℕ) = ↑(xs.take (i+1))+↑(xs.drop (i+1)) := by
    rw [Multiset.coe_add,List.take_append_drop]
  rw [eq,mass_add,pre,zero_add]
  exact (mass_le _ _).trans (by simp)

theorem light_bound (ord : xs.Pairwise (· ≤ ·)) (nonempty : 0 < xs.length)
    (left : e = xs[xs.length/3]'(by omega)) (right : f = xs[2*xs.length/3]'(by omega))
    (limit : light s e f p) (large : Large s p) :
    3 * mass (region s p) ↑xs ≤ 2 * xs.length := by
  rw [left,right] at limit
  rcases limit with both|small|high|no
  · have low := below_rank (R := fun x => x < xs[xs.length/3]'(by omega))
      ord (i := xs.length/3) (by omega) (fun _ h => h)
    have high := above_rank (R := fun x => xs[2*xs.length/3]'(by omega) < x)
      ord (i := 2*xs.length/3) (by omega) (fun _ h => h)
    have bound := mass_union (R := region s p)
      (A := fun x => x < xs[xs.length/3]'(by omega))
      (B := fun x => xs[2*xs.length/3]'(by omega) < x) both ↑xs
    omega
  · have := below_rank ord (i := 2*xs.length/3) (by omega) small
    omega
  · have := above_rank ord (i := xs.length/3) (by omega) high
    omega
  exact (no large).elim

end GMP.Search.Parcel

