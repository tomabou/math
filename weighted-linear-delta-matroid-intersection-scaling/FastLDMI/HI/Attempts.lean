import FastLDMI.HI.Passage

/-!
# Accounting for the widths of the complementary intervals
-/
namespace FastLDMI.HI
open LDMI Finset Sum

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    {B : Board T I R K} {d lo n : ℕ} {x u : V T I R} {D : Directory (V T I R)}

def attempts (B : Board T I R K) (D : Directory (V T I R)) (d : ℕ) (x : V T I R) : ℕ :=
  if 2 * B.level x + 1 = d then Fintype.card I
  else if B.level x ≤ d then D.high (d-B.level x) - D.low (d-B.level x)
  else 0

def toll (B : Board T I R K) (D : Directory (V T I R)) (d r : ℕ) : ℕ :=
  match D.lookup r with
  | none => 0
  | some x => if x ∈ B.assigned then attempts B D d x else 0

namespace Indexed
variable (h : Indexed B D)
include h

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem tries (d : ℕ) (x : V T I R) : attempts B D d x ≤ Fintype.card (V T I R) := by
  rw [attempts]
  split
  · simp [V,Axes,Fintype.card_sum]; omega
  split
  · exact (Nat.sub_le _ _).trans (h.upper _)
  exact Nat.zero_le _

theorem charge_row (m : x ∈ B.assigned) (a : lo ≤ B.rank x) (b : B.rank x < n) :
    attempts B D d x ≤ (B.current d lo n x).card := by
  rw [attempts]
  split
  · rename_i odd
    rw [← card_univ]
    refine card_le_card_of_injOn inr (fun i _ => ?_) inr_injective.injOn
    exact B.now.mpr ⟨mem_disjSum.mpr (.inr ⟨i,mem_univ _,rfl⟩),m,a,b,odd⟩
  split
  · rename_i le
    rw [← Nat.card_Ico]
    apply card_le_card_of_surjOn (Sum.elim B.rank (fun _ => 0))
    intro t ht
    obtain ⟨l,p⟩ := mem_Ico.mp (mem_coe.mp ht)
    obtain ⟨i,e,_⟩ := h.all (p.trans_le (h.upper _))
    subst t
    obtain ⟨k,eq⟩ := (h.band _ _).mp ⟨l,p⟩
    refine ⟨inl i,mem_coe.mpr (B.now.mpr ⟨?_,m,a,b,?_⟩),rfl⟩
    · simpa [Board.targets] using k
    rw [Board.due]; omega
  exact Nat.zero_le _

theorem toll_bound (d r : ℕ) : toll B D d r ≤ Fintype.card (V T I R) := by
  rw [toll]
  split
  · exact Nat.zero_le _
  split
  · exact h.tries _ _
  exact Nat.zero_le _

theorem charge_tolls (le : n ≤ Fintype.card (V T I R)) :
    ∑ r ∈ Ico lo n, toll B D d r ≤ B.costPrefix d lo n := by
  have eq : Ico lo n = (univ.filter (fun i => B.rank i ∈ Ico lo n)).image B.rank := by
    ext r
    constructor
    · intro hr
      obtain ⟨x,e,_⟩ := h.all ((mem_Ico.mp hr).2.trans_le le)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,e.symm ▸ hr⟩,e⟩
    intro hr
    obtain ⟨x,m,rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp m).2
  rw [eq,sum_image h.ranks.injOn,sum_filter,Board.costPrefix]
  apply sum_le_sum
  intro x _
  simp only [toll,h.lookup]
  by_cases k : B.rank x ∈ Ico lo n
  · by_cases m : x ∈ B.assigned
    · simp only [if_pos k,if_pos m]
      exact h.charge_row m (mem_Ico.mp k).1 (mem_Ico.mp k).2
    simp [m]
  simp [k]

end Indexed
end FastLDMI.HI
