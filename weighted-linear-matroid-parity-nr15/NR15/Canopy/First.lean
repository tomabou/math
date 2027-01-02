import NR53.TieLabOldLabels
import NR53.CollectPaid
open NR53.Phys.Reader
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canopy

open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader.Collect
open NR53.Branched NR53.Wedge NR53.Repair.Actual Old
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Fin m} {L : ℕ → Set (Fin n)} {J : ℕ → Set (Fin m)}
  {e : Fin m ↪ Fin n} {U V : Set (Fin n)}

def Seq (L : ℕ → Set (Fin n)) (a b : ℕ) :=
  ∀ k l, a ≤ k → k < l → l < b → L k ⊆ L l ∨
    ∃ t, k ≤ t ∧ t < l ∧ L k ⊆ L t ∧ Disjoint (L t) (L l) ∧
    ∃ i ∈ L t, ∀ j ∈ L l, j < i

def live (n : ℕ) (z : Layer F) := {i : Fin n | active z i.val = true}
def group (n : ℕ) (z : Layer F) := {i : Fin n | Collect.area z (pivot z) i.val = true}

theorem maximum (g : Mem Bool) (a : k < n) (u : g k = true) :
    k ≤ largest g (fun _ => 0) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change k ≤ prefer g (fun _ => 0) n _
    by_cases h : g n = true
    · simp [prefer,h]; omega
    have t : k < n := by
      have : k ≠ n := fun e => h (e ▸ u)
      omega
    simpa [prefer,h,largest] using ih t

theorem group_iff (w : z.1.1.1 = n) :
    i ∈ group n z ↔ i ∈ live n z ∧ z.1.2.1 i.val = pivot z := by
  simp [group,live,Collect.area,w]

theorem opening (w : z.1.1.1 = n) :
    live n (kids z) ⊆ group n z ∧ live n (tail z) ⊆ live n z \ group n z := by
  constructor
  · intro i h
    by_contra g
    change ¬Collect.area z (pivot z) i.val = true at g
    simp [live,active,kids,w,g,blankPile] at h
  intro i h
  by_cases g : i ∈ group n z
  · change Collect.area z (pivot z) i.val = true at g
    simp [live,active,tail,isolate,w,g,blankPile] at h
  refine ⟨?_,g⟩
  change ¬Collect.area z (pivot z) i.val = true at g
  simpa [live,active,tail,isolate,w,tab_in _ _ i.isLt,g] using h

theorem priority (w : z.1.1.1 = n) (v : pending z = true) :
    ∃ i ∈ group n z, ∀ j ∈ live n z \ group n z, j < i := by
  have h : z.1.1.1 ≠ 0 := by intro a;simp [pending,a] at v
  have t : pick z < n := by
    rw [← w]
    rcases largest_bound (active z) (fun _ => 0) z.1.1.1 with a|a
    · exact a
    change pick z = 0 at a
    omega
  have a : active z (pick z) = true := by simpa only [pending,ite_eq_right h] using v
  let i : Fin n := ⟨pick z,t⟩
  have b : i ∈ group n z := (group_iff w).mpr ⟨a,rfl⟩
  refine ⟨i,b,?_⟩
  intro j c
  exact lt_of_le_of_ne (maximum (active z) (j.isLt.trans_eq w.symm) c.1)
    (fun h => c.2 (h ▸ b))


end NR15.Canopy
