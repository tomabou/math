import NR15.Flag.DyadWhole

/-! Reading a copy at a boundary outside its ordinary life sees
all additions up through that boundary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Dyad
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k l t m n w h q : ℕ} {P : ℕ → Prop}
    {e : Bool} {ι : Type*} {T : ι → ℝ}
open scoped Classical

def Safe (P : ℕ → Prop) (n : ℕ) (e : Bool) (q : ℕ) :=
  q = n ∨ ¬ P (visit n e q)

theorem seen (d : 0 < w) (f : ∀ t, P t → t < n) (u : q ≤ n)
    (g : Safe P n e q) (b : Chosen P w k) (i : Inside w k t) :
    stamp n e w k < q ↔ visit n e t < q := by
  have r := fits d f b.1
  rw [Nat.mul_succ] at r
  have y := stamped (e:=e) d r
  have z := visit_lt (e:=e) (f _ (b.1 _ i))
  rcases g with g|g
  · subst q; exact iff_of_true y z
  have a : ¬ Inside w k (visit n e q) := fun h => g (b.1 _ h)
  rw [Inside,Nat.mul_succ] at i a
  cases e <;> simp only [stamp,bound,visit,ite_true,Bool.false_eq_true,ite_false] at a ⊢ <;> omega

variable {A : Type*} [AddCommMonoid A]

def term (P : ℕ → Prop) (n : ℕ) (e : Bool) (w q : ℕ) (g : ℕ → A) (t : ℕ) :=
  if stamp n e w (t/w) < q ∧ Chosen P w (t/w) then g t else 0

theorem fixed_term (d : 0 < w) (g : ℕ → A) :
    (∑ j ∈ range w, term P n e w q g (w*k+j)) =
      if stamp n e w k < q then
        if Chosen P w k then ∑ j ∈ range w, g (w*k+j) else 0 else 0 := by
  have a (j : ℕ) (u : j < w) : (w*k+j)/w = k := by
    rw [← inside_iff d,Inside,Nat.mul_succ]
    omega
  split_ifs with b c
  · exact sum_congr rfl fun j u => by rw [term,a j (mem_range.mp u),ite_eq_left ⟨b,c⟩]
  · exact sum_eq_zero fun j u => by rw [term,a j (mem_range.mp u),ite_eq_right (fun p => c p.2)]
  exact sum_eq_zero fun j u => by rw [term,a j (mem_range.mp u),ite_eq_right (fun p => b p.1)]

theorem entire (d : 0 < w) (f : ∀ t, P t → t < n) (g : ℕ → A) :
    (∑ k ∈ range (n/w), if stamp n e w k < q then
      if Chosen P w k then ∑ j ∈ range w, g (w*k+j) else 0 else 0) =
      ∑ t ∈ range n, term P n e w q g t := by
  have b (m : ℕ) :
      (∑ k ∈ range m, if stamp n e w k < q then
        if Chosen P w k then ∑ j ∈ range w, g (w*k+j) else 0 else 0) =
        ∑ t ∈ range (w*m), term P n e w q g t := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add,fixed_term d]
  rw [b]
  apply sum_subset (range_mono (Nat.mul_div_le _ _))
  intro t _ y
  rw [term]
  apply ite_eq_right
  intro h
  have z : t/w+1 ≤ n/w := (Nat.le_div_iff_mul_le d).mpr
    (by rw [mul_comm]; exact fits d f h.2.1)
  exact y (mem_range.mpr ((here d).2.trans_le (Nat.mul_le_mul_left w z)))

end NR15.Flag.Dyad
