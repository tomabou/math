import NR15.Tier.Index
/-! Compact the active columns, black first, keeping both maps. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR15.Tier.Stream Finset
abbrev Tape := Index × Index × Mem Bool
namespace Tape
def build (n : ℕ) (ok shade : Mem Bool) : Tape :=
  (index (fun i => ok i && shade i) n,index (fun i => ok i && !shade i) n,shade)
variable (a : Tape)
abbrev dark := a.1.1
abbrev size := a.1.1+a.2.1.1
def loc (i : ℕ) := if a.2.2 i then a.1.2.2 i else dark a+a.2.1.2.2 i
def src (j : ℕ) := if j < dark a then a.1.2.1 j else a.2.1.2.1 (j-dark a)

variable (n : ℕ) (ok shade : Mem Bool)
local notation "p" => build n ok shade

theorem forward (i : ℕ) (l : i < n) (h : ok i = true) :
    loc p i < size p ∧ src p (loc p i) = i ∧ (loc p i < dark p ↔ shade i = true) := by
  cases t : shade i
  · obtain ⟨b,e⟩ := (indexed (fun j => ok j && !shade j) n).upper i l (by simp [h,t])
    simp [loc,src,build,t,dark,size,e,b]
  obtain ⟨b,e⟩ := (indexed (fun j => ok j && shade j) n).upper i l (by simp [h,t])
  simp [loc,src,build,t,dark,size,e,b]
  omega

theorem backward (j : ℕ) (l : j < size p) :
    src p j < n ∧ ok (src p j) = true ∧ loc p (src p j) = j := by
  by_cases m : j < dark p
  · obtain ⟨a,b,c⟩ := (indexed (fun i => ok i && shade i) n).lower j m
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp b
    rw [src,ite_eq_left m]
    exact ⟨a,u,(ite_eq_left v).trans c⟩
  have k : j - dark p < (index (fun i => ok i && !shade i) n).1 := by
    simp only [size,dark,build] at *
    omega
  obtain ⟨a,b,c⟩ := (indexed (fun i => ok i && !shade i) n).lower _ k
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp b
  rw [src,ite_eq_right m]
  refine ⟨a,u,?_⟩
  have w := Bool.not_eq_true' _ |>.mp v
  have q : ¬ shade ((index (fun i => ok i && !shade i) n).2.1 (j-dark p)) = true := by rw [w];decide
  rw [loc]
  exact (ite_eq_right q).trans ((congrArg (Nat.add (dark p)) c).trans (Nat.add_sub_of_le (le_of_not_gt m)))

theorem bij : Set.BijOn (loc p) {i | i < n ∧ ok i = true} {j | j < size p} := by
  refine ⟨fun i h => (forward n ok shade i h.1 h.2).1,?_,?_⟩
  · intro i b j c e
    exact ((forward n ok shade i b.1 b.2).2.1.symm.trans (congrArg (src p) e)).trans
      (forward n ok shade j c.1 c.2).2.1
  intro j b
  obtain ⟨l,m,t⟩ := backward n ok shade j b
  exact ⟨_,⟨l,m⟩,t⟩

theorem bound : size p ≤ n := by
  let k : Fin (size p) → Fin n := fun i => ⟨src p i.val,(backward n ok shade _ i.isLt).1⟩
  have h : Function.Injective k := by
    intro i j e
    exact Fin.ext (((backward n ok shade _ i.isLt).2.2.symm.trans
      (congrArg (loc p) (congrArg Fin.val e))).trans (backward n ok shade _ j.isLt).2.2)
  simpa using Fintype.card_le_of_injective _ h

end Tape
end NR15.Tier.Market
