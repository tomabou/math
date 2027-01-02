import NR15.Tier.SyMove
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}

def Safe (A : ArrayIn F) (r : Arc F) (t k d : ℕ) :=
  ∀ i < A.1, probe (A.2 i).2 r.2 ≠ 0 → ↑(k*d : ℕ) ≤ slack (A.2 i) r t
def Touch (A : ArrayIn F) (r : Arc F) (t k d : ℕ) :=
  0 < k ∧ Hit A (t+d) (total r k d)
def Clear (A : ArrayIn F) (r : Arc F) (t k d : ℕ) :=
  Safe A r t k d ∧ ¬Touch A r t k d

structure Legal (A : ArrayIn F) (s : State F) (g : Mode F) (d : ℕ) : Prop where
  pos : 0 < d
  small : g.1 < 3
  valid : expires s g → d ≤ (coil s).1
  one : Safe A (left s) (time s) (first g) d
  two : Safe A (rolled s g) (time s) (last g) d

def Event (A : ArrayIn F) (s : State F) (g : Mode F) (d : ℕ) :=
  opens s g d ∨ Touch A (left s) (time s) (first g) d ∨
    Touch A (rolled s g) (time s) (last g) d

theorem Safe.high (h : Safe A r t k d) : Hi A (t+d) (total r k d) := by
  intro i e z
  rw [total_slack,sub_nonneg]
  exact h i e z

theorem Safe.mono (h : Safe A r t k d) (p : e ≤ d) : Safe A r t k e := by
  intro i u z
  exact (Int.ofNat_le.mpr (Nat.mul_le_mul_left _ p)).trans (h i u z)

theorem Safe.early (h : Safe A r t k d) (p : e < d) : ¬Touch A r t k e := by
  rintro ⟨u,v⟩
  obtain ⟨i,b,w,y⟩ := v.witness
  rw [total_slack,sub_eq_zero] at w
  have n := h _ b y
  have m := Nat.mul_lt_mul_of_pos_left p u
  omega

theorem Safe.later (h : Safe A r t k (d+e)) :
    Safe A (total r k d) (t+d) k e := by
  intro i u z
  have y := h i u z
  rw [Nat.mul_add] at y
  rw [total_slack]
  omega

theorem touch_total :
    Touch A (total r k d) (t+d) k e ↔ Touch A r t k (d+e) := by
  rw [Touch,Touch,total_comp,add_assoc]

theorem still (a r : Arc F) (t d : ℕ) :
    value a (total r 0 d) (t+d) = value a r t := by
  rw [value,total_slack,zero_mul,Nat.cast_zero,sub_zero]
  rfl

theorem same : Hit A (t+d) (total r 0 d) ↔ Hit A t r := by simp [Hit,still]

theorem Legal.strict (h : Legal A s g d) (p : e < d) (a : 0 < e) :
    Legal A s g e ∧ ¬Event A s g e := by
  refine ⟨⟨a,h.small,fun y => p.le.trans (h.valid y),h.one.mono p.le,h.two.mono p.le⟩,?_⟩
  rintro (⟨b,rfl⟩|b|b)
  · exact p.not_ge (h.valid b)
  · exact h.one.early p b
  exact h.two.early p b

end NR15.Solo
