import NR15.Tier.FeSetup
import NR53.Amortized
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Finset
variable {I : Type*} {T : I → ℝ} {F : Type} [Field F] [DecidableEq F]
  {n m i j t u : ℕ} {f : Mem ℕ}


def distribute (f : Mem ℕ) : ℕ → Mem Ids :=
  scan (fun _ => (0,fun _ => 0)) fun i b => store b (f i) (pushId i (b (f i)))

theorem distribute_next (f : Mem ℕ) (n : ℕ) :
    distribute f (n+1) = store (distribute f n) (f n) (pushId n (distribute f n (f n))) := rfl

def contains (x : Ids) (i : ℕ) := ∃ j < x.1, x.2 j = i

theorem pushed (x : Ids) (a i : ℕ) :
    contains (pushId a x) i ↔ contains x i ∨ a = i := by
  constructor
  · rintro ⟨j,v,r⟩
    change j < x.1+1 at v
    change store x.2 x.1 a j = i at r
    rcases (Nat.le_of_lt_succ v).eq_or_lt with rfl|w
    · right; rwa [store_same] at r
    left
    exact ⟨j,w,(store_other _ _ w.ne).symm.trans r⟩
  rintro (⟨j,v,r⟩|rfl)
  · exact ⟨j,Nat.lt_succ_of_lt v,(store_other _ _ v.ne).trans r⟩
  exact ⟨x.1,Nat.lt_succ_self _,store_same ..⟩

theorem contains_at (t n i : ℕ) :
    contains (distribute f n t) i ↔ i < n ∧ f i = t := by
  induction n with
  | zero =>
    change (∃ j < 0, _ = i) ↔ _
    simp
  | succ n ih =>
    rw [distribute_next]
    by_cases v : t = f n
    · subst t
      rw [store_same,pushed,ih]
      constructor
      · rintro (⟨b,e⟩|rfl)
        · exact ⟨by omega,e⟩
        exact ⟨by omega,rfl⟩
      rintro ⟨b,e⟩
      rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|b
      · exact Or.inr rfl
      exact Or.inl ⟨b,e⟩
    rw [store_other _ _ v,ih]
    constructor
    · exact fun ⟨b,e⟩ => ⟨Nat.lt_succ_of_lt b,e⟩
    rintro ⟨b,e⟩
    exact ⟨lt_of_le_of_ne (Nat.le_of_lt_succ b) (by rintro rfl;exact v e.symm),e⟩

theorem budget_distribute (f : Mem ℕ) (n m : ℕ) :
    ∑ t ∈ range m, (distribute f n t).1 ≤ n := by
  induction n with
  | zero =>
    change ∑ _t ∈ range m, 0 ≤ (0:ℕ)
    simp
  | succ n ih =>
    have r (t : ℕ) : (distribute f (n+1) t).1 =
        (distribute f n t).1 + (if t = f n then 1 else 0) := by
      rw [distribute_next]
      by_cases e : t = f n
      · subst t;rw [store_same,ite_eq_left rfl];rfl
      rw [store_other _ _ e,ite_eq_right e,add_zero]
    simp only [r,sum_add_distrib,sum_ite_eq']
    split <;> omega

variable {A : Type}

def assign (x : Ids) (a g : Mem A) : ℕ → Mem A :=
  scan a (fun j b => store b (x.2 j) (g (x.2 j)))

def replaceAt (x : Ids) (a g : Mem A) := assign x a g x.1

open scoped Classical in
theorem replaced (x : Ids) (a g : Mem A) (i : ℕ) [Decidable (contains x i)] :
    replaceAt x a g i = if contains x i then g i else a i := by
  have r (k) : assign x a g k i = if ∃ j < k, x.2 j = i then g i else a i := by
    induction k with
    | zero => exact (ite_eq_right (by simp)).symm
    | succ k ih =>
      change store (assign x a g k) (x.2 k) (g (x.2 k)) i = _
      by_cases e : i = x.2 k
      · subst i
        rw [store_same,ite_eq_left (by exact ⟨k,Nat.lt_succ_self _,rfl⟩)]
      rw [store_other _ _ e,ih]
      apply if_congr _ rfl rfl
      exact ⟨fun ⟨j,v,r⟩ => ⟨j,Nat.lt_succ_of_lt v,r⟩, fun ⟨j,b,r⟩ =>
        ⟨j,lt_of_le_of_ne (Nat.le_of_lt_succ b) (by rintro rfl;exact e r.symm),r⟩⟩
  exact (r x.1).trans (if_congr Iff.rfl rfl rfl)

open scoped Classical in
theorem update_at (n t : ℕ) (a g : Mem A) (e : i < n) :
    replaceAt (distribute f n t) a g i = if f i = t then g i else a i := by
  rw [replaced,if_congr ((contains_at _ _ _).trans (and_iff_right e)) rfl rfl]

end NR53.Recovery.Mid.Fir.Fast
