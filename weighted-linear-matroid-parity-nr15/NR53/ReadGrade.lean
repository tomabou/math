import NR53.TwoPart

/-! P.5. A positive extension of a branch can keep only the
empty term and terms of degree two containing the chosen pivot. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J : Type} [Field F] [DecidableEq I] [DecidableEq J]
  {p s : I → ℤ} {w b u d : ℤ} {x y z t : Ext F (I → F)}

section

def stretch (p : I → ℤ) (j : I) (a : ℤ) (i : I) :=
  if j = i then p i + a else p i - a

theorem stretch_weight (p : I → ℤ) (j : I) (a : ℤ) {l : List I} (n : l.Nodup) :
    weight (stretch p j a) l = weight p l - l.length * a + if j ∈ l then 2*a else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨v,h⟩ := List.nodup_cons.mp n
    rw [weight_cons,weight_cons,ih h,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,stretch]
    by_cases e : j = i
    · subst i; simp [v]; ring
    · simp only [List.mem_cons,e,false_or,ite_false]
      ring

variable {a : ℤ}

theorem stretch_eq (p : I → ℤ) (j i k : I) (a : ℤ) (n : i ≠ k) :
    weight (stretch p j a) [i,k] =
      if j = i ∨ j = k then weight p [i,k] else weight p [i,k] - 2*a := by
  rw [stretch_weight _ _ _ (by simp [n])]
  simp only [List.mem_cons,List.not_mem_nil,or_false,List.length_cons,List.length_nil]
  split <;> simp

theorem Polys.stretch_part (c : Polys p s w b x y) (v : ∀ i, s i % 2 = 1)
    (e : b % 2 = 0) (j : I) (h : 0 < a) :
    Exposure (stretch p j a) s w b x (focus j y) := by
  induction c with
  | zero => rw [map_zero]; exact .zero
  | add _ _ l r => rw [map_add]; exact l.add r
  | scale q _ g => rw [map_smul]; exact g.scale q
  | leaf l n u t =>
    have m := (Exposure.of_term (F := F) (stretch p j a) s l).change rfl t
    cases l with
    | nil =>
      change Exposure _ _ _ _ 1 (focus j (if (0:ℤ) = w then 1 else 0))
      split
      next r => rw [focus_empty]; exact m.change r rfl
      next r => rw [map_zero]; exact m.up (lt_of_le_of_ne u r)
    | cons i l =>
      cases l with
      | nil =>
        simp only [weight_cons,weight_nil,add_zero] at t
        have := v i
        omega
      | cons k l =>
        cases l with
        | nil =>
          rw [stretch_eq p j i k a (by simpa using n)] at m
          by_cases q : j = i ∨ j = k
          · rw [ite_eq_left q] at m
            split
            next y =>
              rw [focus_pair,ite_eq_left q]
              exact m.change y rfl
            next y =>
              rw [map_zero]
              exact m.up (lt_of_le_of_ne u y)
          · rw [ite_eq_right q] at m
            rw [apply_ite (focus j),focus_pair,ite_eq_right q,map_zero,ite_self]
            exact m.up (by omega)
        | cons r l =>
          rw [apply_ite (focus j),focus_long,map_zero,ite_self]
          apply m.up
          rw [stretch_weight _ _ _ n]
          have z : (3:ℤ)*a ≤ ((i::k::r::l).length:ℤ)*a :=
            mul_le_mul_of_nonneg_right (by simp; omega) h.le
          split <;> omega

theorem Exposure.stretch_part (c : Exposure p s w b x y) (v : ∀ i, s i % 2 = 1)
    (e : b % 2 = 0) (j : I) (h : 0 < a) :
    Exposure (stretch p j a) s w b x (focus j y) :=
  c.polys.stretch_part v e j h

end

/-! Read the price and the side of a surviving scalar or direction
without making a choice of basis order. -/
section

theorem priced_coord (p s : I → ℤ) (i : I) :
    Priced p s (-p i) (-s i) (coord F i) (coord F i) := by
  constructor
  · intro j h
    have q : i = j := by
      by_contra u
      apply h; simp [coord,axis,u]
    subst j; simp
  · intro j
    by_cases q : i = j
    · subst j; simp
    · simp [coord,axis,q]

theorem Exposure.read_zero (c : Exposure p s w b x y) (e : vac y ≠ 0) :
    w = 0 ∧ b = 0 := by
  have m := c.scalar
  rw [m.2] at e
  split at e
  next a => exact ⟨a,(m.1 e).2⟩
  · exact (e rfl).elim

theorem Exposure.read_pair (c : Exposure p s w b x y) (j i : I)
    (e : response (coord F j) y i ≠ 0) :
    p j + p i = w ∧ s j + s i = b := by
  obtain ⟨v,u⟩ := ((c.cut_pair (priced_coord _ _ j)).cut_pair
    (priced_coord _ _ i)).read_zero e
  constructor <;> omega

omit [DecidableEq I] in
theorem response_zero (j : I) : response (coord F j) x j = 0 := by
  change vac (cut (coord F j) (cut (coord F j) x)) = 0
  rw [CliffordAlgebra.contractLeft_contractLeft,map_zero]

end

end NR53.Wedge
