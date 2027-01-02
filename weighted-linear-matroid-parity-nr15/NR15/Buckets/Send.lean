import NR15.Buckets.Box
import NR53.Amortized
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Buckets

open NR53 NR15.Run NR15.WP NR15.Gate Finset
variable {F : Type} [Field F] [DecidableEq F] {X Y Z : Type} {I : Type*}
  {S : Finset ℕ} {i j k l n m q w b t u a d r v : ℕ} {g f p h : Mem ℕ}
  {δ τ C : ℝ} {e : Mem Bool} {β : Bool}
variable {x : Box} {α : Mem (ℕ × ℕ)}

abbrev Data := ℕ × Mem (ℕ × ℕ)
def spread (α : Mem (ℕ × ℕ)) : ℕ → Box
  | 0 => none
  | n+1 => emit (spread α n) (α n).1 n (α n).2
def amount (α : Mem (ℕ × ℕ)) (n : ℕ) := ∑ i ∈ range n, (α i).2
def order (v : Data) := spread v.2 v.1

theorem pop_spread : pop (spread α n) m ≤ amount α n := by
  induction n with
  | zero => simp [spread,none,pop,amount]
  | succ n ih =>
    rw [amount,sum_range_succ,spread]
    exact pop_emit.trans (Nat.add_le_add_right ih _)

theorem spread_has (u : j < n) (l : (α j).1 ≤ i) (v : i < (α j).1 + (α j).2) :
    has (spread α n i) j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [spread];apply emit_has
    rcases (Nat.le_of_lt_succ u).eq_or_lt with h|h
    · subst j;exact .inr ⟨rfl,l,v⟩
    exact .inl (ih h)

theorem quick_order : Quick F (fun v : Data => amount v.2 v.1 + v.1) order := by
  let f (v : Data) := amount v.2 v.1 + v.1
  let U (v : Data) (i : ℕ) := ((v.2 i).2:ℝ)+1
  let n := fun v : Data => v.1
  refine Paid.amortized (a:=id) (s:=fun v : Data => spread v.2) (n:=n) (U:=U)
    (Quick.unit f) (fun _ _ _ => le_add_of_nonneg_left (by positivity)) 1 ?_
    (Fixed.left.paid _ (Quick.unit f)) (Quick.fixed f ?_) ?_
  · intro i
    dsimp only [U,f,n,amount]
    rw [sum_add_distrib];simp;try linarith
  · simp only [spread];circuit
  let r := fun a : (Data × ℕ) × Box => (a.2,(a.1.1.2 a.1.2).1,a.1.2,(a.1.1.2 a.1.2).2)
  have u₀ : Budget (fun j : Tick n => U j.1 j.2.val) :=
    fun _ => le_add_of_nonneg_left (by positivity)
  let A := fun j : Tick n => ((j.1,j.2.val),spread j.1.2 j.2.val)
  exact ((show Fixed F r by unfold r;circuit).paid A u₀).seq
    (Paid.pull (quick_emit (F:=F)) (fun j : Tick n => r (A j)))


end NR15.Buckets
