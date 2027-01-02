import NR15.Sponsor.Route

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}

def cap (t : ℕ) (p : Mem ℕ) (i : ℕ) := t*(top t p i + 1)
def gift (t : ℕ) (p : Mem ℕ) (i m : ℕ) := min m (cap t p i - p i)
def fund (t : ℕ) (p : Mem ℕ) (i m : ℕ) := store p i (p i + gift t p i m)

theorem cap_gt (ht : 0 < t) : p i < cap t p i := by
  rw [cap,mul_comm]
  exact (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)

theorem gift_pos (ht : 0 < t) (hm : 0 < m) : 0 < gift t p i m :=
  lt_min hm (Nat.sub_pos_of_lt (cap_gt ht))

theorem gift_le : gift t p i m ≤ m := min_le_left ..

theorem fund_ge : p ≤ fund t p i m := by
  intro k
  by_cases g : k = i
  · subst k;simp [fund]
  exact (store_other _ _ g).ge

theorem fund_at : fund t p i m i = p i + gift t p i m := by simp [fund]

theorem fund_cap (ht : 0 < t) : fund t p i m i ≤ cap t p i := by
  rw [fund_at]
  have : p i < cap t p i := cap_gt ht
  unfold gift;omega

theorem top_mono (t : ℕ) (u : p ≤ q) : top t p ≤ top t q :=
  fun _ => Nat.div_le_div_right (u _)

theorem top_paid (ht : 0 < t) :
    top t (fund t p i m) i ≤ top t p i + 1 ∧
    (gift t p i m < m → top t (fund t p i m) i = top t p i + 1) := by
  have y : top t (fund t p i m) i ≤ top t p i + 1 :=
    Nat.le_of_mul_le_mul_left ((Nat.mul_div_le _ _).trans (fund_cap ht)) ht
  refine ⟨y,fun g => le_antisymm y ?_⟩
  apply (Nat.le_div_iff_mul_le ht).mpr
  rw [mul_comm,fund_at]
  change cap t p i ≤ _
  unfold gift at *
  omega

theorem fund_limit (ht : 0 < t) (L : Limit S w t p) (g : p i < t*w i) :
    Limit S w t (fund t p i m) := by
  intro j v
  by_cases e : j = i
  · subst j; exact (fund_cap ht).trans (Nat.mul_le_mul_left _ (top_lt g))
  rw [fund,store_other _ _ e]; exact L _ v

def Trail (S : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (t : ℕ) (p : Mem ℕ) :=
  ∀ i ∈ S, ∀ k < top t p i, e i k ≠ i → t*w (e i k) ≤ p (e i k)

theorem Trail.fund (L : Trail S w e t p) (ht : 0 < t)
    (g : p i < t*w i) (y : Free w e t p i) :
    Trail S w e t (fund t p i m) := by
  intro j a k l n
  apply le_trans _ (fund_ge _)
  by_cases u : k < top t p j
  · exact L _ a _ u n
  by_cases j₀ : j = i
  · subst j
    have k₀ : k = top t p i := by
      have := (top_paid (m:=m) (i:=i) (p:=p) ht).1
      omega
    subst k
    by_contra! z
    exact n ((ite_eq_left (And.intro g z)).symm.trans (show wait w e t p i = i from y))
  rw [top, Sponsor.fund,store_other _ _ j₀] at l
  exact (u l).elim


end NR15.Sponsor
