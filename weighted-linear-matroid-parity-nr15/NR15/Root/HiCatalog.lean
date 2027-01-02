import NR15.Cedar.Order

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

def count (f : Replace.Packet F) (i : Fin n) (k : ℕ) := (code f i.val k).length

theorem succ (m : i ∈ P k) : count f i (k+1) = count f i k + 1 := by
  simp only [count,at_head m,List.length_cons]

theorem equal (m : i ∉ P k) : count f i (k+1) = count f i k := by
  simp only [count,skipped m]

theorem mono (f : Replace.Packet F) (i : Fin n) : Monotone (count f i) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases m : i ∈ Old.area n f k
  · rw [succ m];omega
  exact (equal m).ge

theorem inc (m : i ∈ P k) (c : k < t) :
    count f i k < count f i t :=
  calc
    _ < count f i k + 1 := Nat.lt_succ_self _
    _ = count f i (k+1) := (succ m).symm
    _ ≤ count f i t := mono f i c

theorem selected (e : a < count f i t) :
    ∃ k < t, i ∈ P k ∧ count f i k = a := by
  induction t with
  | zero => exact False.elim ((Nat.not_lt_zero a) e)
  | succ t ih =>
    by_cases h : a < count f i t
    · obtain ⟨k,b,u,w⟩ := ih h
      exact ⟨k,Nat.lt_succ_of_lt b,u,w⟩
    by_cases m : i ∈ P t
    · refine ⟨t,Nat.lt_succ_self _,m,?_⟩
      rw [succ m] at e;omega
    exact False.elim (h ((equal m) ▸ e))

theorem unique (m : i ∈ P k) (q : i ∈ P l)
    (e : count f i k = count f i l) : k = l := by
  rcases lt_trichotomy k l with u|u|u
  · exact False.elim ((inc m u).ne e)
  · exact u
  exact False.elim ((inc q u).ne e.symm)

theorem earlier (m : i ∈ P k) (_q : i ∈ P l) :
    count f i k < count f i l ↔ k < l :=
  ⟨fun h => lt_of_not_ge (fun r => h.not_ge (mono _ _ r)),inc m⟩

def above (f : Replace.Packet F) (i : Fin n) (t k : ℕ) :=
  count f i t - count f i (k+1)

theorem up (m : i ∈ P k) (u : k < t) :
    count f i k + 1 + above f i t k = count f i t := by
  have b := inc m u
  rw [above,succ m]; omega

theorem before (m : i ∈ P k) (q : i ∈ P l) (a : k < t) (b : l < t) :
    above f i t l < above f i t k ↔ k < l := by
  rw [← earlier m q]
  have := up m a;have := up q b;omega

theorem rank (h : Marked n f t) (a : k < t) (m : i ∈ P k) (q : j ∈ P k) :
    above f i t k = above f j t k := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases (Nat.le_of_lt_succ a).eq_or_lt with rfl|c
    · simp [above]
    have v := ih h.first c
    have e₁ := up m c
    have e₂ := up q c
    have e₃ := up m a
    have e₄ := up q a
    have eq : i ∈ P t ↔ j ∈ P t := by
      exact ⟨fun y => h.sorted.nested (Nat.zero_le _) c.le (Nat.lt_succ_self _) m y q,
        fun y => h.sorted.nested (Nat.zero_le _) c.le (Nat.lt_succ_self _) q y m⟩
    by_cases d : i ∈ P t
    · rw [succ d] at e₃
      rw [succ (eq.mp d)] at e₄
      omega
    rw [equal d] at e₃
    rw [equal (eq.not.mp d)] at e₄
    omega

theorem at_level (q : i ∈ P k) (b : k < t) :
    (code f i.val t)[above f i t k]? = some (item f k i.val) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|c
    · rw [at_head q,above,Nat.sub_self];rfl
    by_cases m : i ∈ P t
    · have v : above f i (t+1) k = above f i t k + 1 := by
        have r := up q b
        rw [succ m] at r
        have := up q c
        omega
      rw [at_head m,v,List.getElem?_cons_succ];exact ih c
    rw [skipped m,above,equal m];exact ih c

end Logbook
end NR15.Root.High
