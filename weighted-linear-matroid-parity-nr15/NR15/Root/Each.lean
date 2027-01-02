import NR15.Root.WhiteCost

/-! Prefix reasoning for variable-fee scans. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run Finset
variable {X Y : Type} {x : X} {y z : Y} {n : ℕ} {c d t : ℝ}
  {s : X → Y} {p : Row ((X × ℕ) × Y) Y}

def Sequence (s : X → Y) (p : Row ((X × ℕ) × Y) Y) (x : X) (n : ℕ) (y : Y) (t : ℝ) :=
  ∃ v : ℕ → Y, ∃ c : ℕ → ℝ, v 0 = s x ∧ v n = y ∧
    (∀ i < n, 1 ≤ c i ∧ p ((x,i),v i) (v (i+1)) (c i)) ∧ (∑ i ∈ range n, c i) ≤ t

theorem Sequence.nil (s : X → Y) (p : Row ((X × ℕ) × Y) Y) (x : X) :
    Sequence s p x 0 (s x) 0 := ⟨fun _ => s x,fun _ => 0,rfl,rfl,by simp,by simp⟩

theorem Sequence.append (u : Sequence s p x n y t) (h : 1 ≤ d)
    (v : p ((x,n),y) z d) : Sequence s p x (n+1) z (t+d) := by
  obtain ⟨w,c,r,g,e,b⟩ := u
  refine ⟨store w (n+1) z,store c n d,
    (store_other _ _ (Nat.succ_ne_zero _).symm).trans r,store_same ..,?_,?_⟩
  · intro i m
    by_cases k : i = n
    · subst i
      rw [store_same,store_same,store_other _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)),g]
      exact ⟨h,v⟩
    rw [store_other _ _ k,store_other _ _ (by omega : i ≠ n+1),
      store_other _ _ (by omega : i+1 ≠ n+1)]
    exact e _ (by omega)
  rw [sum_range_succ,store_same]
  exact add_le_add (le_trans (le_of_eq (sum_congr rfl
    (fun i m => store_other _ _ (mem_range.mp m).ne))) b) le_rfl

theorem Sequence.pass {m : X → ℕ} (u : Sequence s p x (m x) y t) (h : 1 ≤ d) (v : t ≤ d) :
    Pass m s p x y d := by
  obtain ⟨w,c,r,g,e,b⟩ := u
  exact ⟨h,w,c,r,g,e,b.trans v⟩

end NR15.Root.DNS
