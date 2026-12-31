import NR53.ReserveCost
import NR53.Buckets

/-! Group records by a single scalar key. Each nonempty bucket is built by checked scalar insertions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.ByKey
open Finset Front
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j l k : ℕ} {x : I → X} {N : X → ℕ} {a b f : ℕ → ℕ} {p : ℕ → Bool}
  {A B G : X × ℕ → ℕ} {P : X × ℕ → Bool}

def lists (a : ℕ → ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :=
  scan Reserve.base (fun i y => if p i then one y (a i) (f i) else y)

theorem list_spec (a : ℕ → ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (n : ℕ) :
    Good (lists a p f n) ∧
    ∀ k l, nearby (lists a p f n) k l ↔ ∃ i < n, p i = true ∧ a i = k ∧ f i = l := by
  induction n with
  | zero =>
    exact ⟨good_base,by simp [lists,scan,nearby,hit,base,blank]⟩
  | succ n ih =>
    have step : lists a p f (n+1) = if p n then one (lists a p f n) (a n) (f n)
        else lists a p f n := rfl
    rw [step]
    by_cases t : p n = true
    · rw [ite_eq_left t]
      refine ⟨(one_more ..).good ih.1,?_⟩
      intro k l
      rw [one_hit ih.1,ih.2]
      constructor
      · rintro (⟨i,h,e⟩|⟨rfl,rfl⟩)
        · exact ⟨i,Nat.lt_succ_of_lt h,e⟩
        exact ⟨n,lt_add_one _,t,rfl,rfl⟩
      rintro ⟨i,h,e,u,v⟩
      rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|r
      · exact .inr ⟨u.symm,v.symm⟩
      exact .inl ⟨i,r,e,u,v⟩
    rw [ite_eq_right t]
    refine ⟨ih.1,fun k l => (ih.2 k l).trans ?_⟩
    exact ⟨fun ⟨i,h,r⟩ => ⟨i,Nat.lt_succ_of_lt h,r⟩,fun ⟨i,h,e⟩ =>
      ⟨i,lt_of_le_of_ne (Nat.le_of_lt_succ h) (fun u => t (u ▸ e.1)),e⟩⟩

end NR53.Reserve.ByKey
