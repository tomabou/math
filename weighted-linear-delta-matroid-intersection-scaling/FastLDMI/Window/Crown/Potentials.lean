import FastLDMI.Window.Crown.Core

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Crown
variable {V K : Type} [DecidableEq V]
  {i j h k p : V} {C H J D : Finset V} {m g : V → V} {l z : List V}
  {n u : ℕ} {v : Axis V}

/-- Area of the diagonal blocks of a partition. -/
def area (C : Finset V) (m : V → V) := ∑ i ∈ C, (part C m i).card

def light (C : Finset V) (m : V → V) := ∑ i ∈ C, Nat.log 2 (part C m i).card

def sites (C : Finset V) (m : V → V) := ∑ i ∈ C, if m i = i then 1 else 0

def spare (C : Finset V) (m : V → V) := ∑ i ∈ C, if m i = i then 0 else 1

theorem area_bound (C : Finset V) (m : V → V) : area C m ≤ C.card^2 := by
  have p := sum_le_sum (s:=C) (fun i _ => card_le_card (inside (m:=m) (C:=C) (i:=i)))
  simpa [area,pow_two] using p

theorem light_bound (C : Finset V) (m : V → V) :
    light C m ≤ C.card*Nat.log 2 C.card := by
  have p := sum_le_sum (s:=C) (fun i _ =>
    Nat.log_mono_right (b:=2) (card_le_card (inside (m:=m) (C:=C) (i:=i))))
  simpa [light] using p

theorem total (C : Finset V) (m : V → V) : spare C m + sites C m = C.card := by
  unfold spare sites
  rw [← sum_add_distrib]
  conv => rhs; rw [card_eq_sum_ones]
  apply sum_congr rfl
  intro i _; split <;> simp [*]

theorem spare_bound (C : Finset V) (m : V → V) : spare C m ≤ C.card :=
  (Nat.le_add_right _ _).trans_eq (total _ _)

theorem sites_eq (C : Finset V) (m : V → V) :
    sites C m = (C.filter fun i => m i = i).card := by
  simp [sites]

theorem split (a : i ∈ C) (b : j ∈ C) (u : m i ≠ m j)
    (p : ∀ i ∈ C, m i ∈ C) (w : ∀ i ∈ C, m (m i) = m i) :
    2 ≤ sites C m := by
  rw [sites_eq]
  have x : ({m i,m j} : Finset V) ⊆ C.filter (fun i => m i = i) := by
    intro z x
    rcases mem_insert.mp x with rfl|r
    · exact mem_filter.mpr ⟨p i a,w i a⟩
    obtain rfl := mem_singleton.mp r
    exact mem_filter.mpr ⟨p j b,w j b⟩
  exact le_trans (card_pair u).symm.le (card_le_card x)

namespace Major
variable (big : Major C m H)
include big

theorem area : Crown.area C m + C.card*(C \ H).card ≤ C.card^2 := by
  have p : Crown.area C m ≤ C.card*H.card := by
    simpa [Crown.area] using sum_le_sum big.best
  rw [pow_two]
  exact (Nat.add_le_add_right p _).trans_eq (by rw [← mul_add,add_comm H.card,big.width])

theorem light : Crown.light C m + (C \ H).card ≤ C.card * Nat.log 2 C.card := by
  have w (i : V) (p : i ∈ C) :
      Nat.log 2 (part C m i).card + (if i ∈ C \ H then 1 else 0) ≤ Nat.log 2 C.card := by
    split
    · rename_i x
      have r := card_pos.mpr ⟨i,nonempty (m:=m) p⟩
      rw [← Nat.log_mul_base (by decide) r.ne',mul_comm]
      exact Nat.log_mono_right (big.half x)
    rw [add_zero]; exact Nat.log_mono_right (card_le_card inside)
  have c := sum_le_sum w
  rw [sum_add_distrib,sum_ite,sum_const_zero,add_zero,sum_const,sum_const] at c
  rw [show C.filter (fun i => i ∈ C \ H) = C \ H by ext; simp] at c
  simpa [Crown.light] using c

end Major

end Crown

end
end FastLDMI.Gliding
