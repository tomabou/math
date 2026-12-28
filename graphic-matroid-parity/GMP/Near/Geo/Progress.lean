import GMP.Near.Geo.Block

/-!
# Binary carrying and its accounting identity
-/

namespace GMP.Near.Geo.Block

open GMP.Near.Micro

def left (u : Block) : Block := (u.1-1,2*u.2)
def right (u : Block) : Block := (u.1-1,2*u.2+1)

variable {u v : Block} {H n i h j : ℕ}

theorem halves (hu : 0 < u.1) :
    start (left u) = start u ∧ stop (left u) = start (right u) ∧
    stop (right u) = stop u := by
  rcases u with ⟨h,a⟩
  cases h with
  | zero => exact (Nat.lt_irrefl _ hu).elim
  | succ h =>
    simp only [left,right,start,stop,Nat.add_sub_cancel,pow_succ]
    exact ⟨by ring,trivial,by ring⟩

theorem union (hu : 0 < u.1) (i : ℕ) :
    member u i ↔ member (left u) i ∨ member (right u) i := by
  obtain ⟨s,m,t⟩ := halves hu
  have a : start (left u) < stop (left u) := by rw [width]; exact Nat.lt_add_of_pos_right (pos _)
  have b : start (right u) < stop (right u) := by rw [width]; exact Nat.lt_add_of_pos_right (pos _)
  unfold member
  omega

theorem disjoint (hu : 0 < u.1) : ¬(member (left u) i ∧ member (right u) i) := by
  rintro ⟨a,b⟩
  exact a.2.not_ge ((halves hu).2.1.le.trans b.1)

abbrev fire (n h : ℕ) := (n+1) % 2^h = 0

def built (H n j : ℕ) (u : Block) :=
  complete H n u ∨ complete H (n+1) u ∧ u.1 < j

theorem later (a : complete H n u) : complete H (n+1) u :=
  complete_iff.mpr ⟨a.1,(complete_iff.mp a).2.trans (Nat.le_succ _)⟩

theorem built_first : built H n 0 u ↔ complete H n u := by simp [built]

theorem built_last : built H n (H+1) u ↔ complete H (n+1) u := by
  constructor
  · rintro (a|⟨a,_⟩)
    · exact later a
    exact a
  intro a
  exact Or.inr ⟨a,Nat.lt_succ_of_le a.1⟩

theorem stage (hj : j ≤ H) :
    built H n (j+1) u ↔ built H n j u ∨ fire n j ∧ u = recent (n+1) j := by
  by_cases eq : u.1 = j
  · rcases u with ⟨h,b⟩
    change h = j at eq
    subst h
    simp only [built,complete,fire,recent,Prod.mk.injEq,true_and,hj,Nat.lt_succ_self,
      and_true,lt_self_iff_false,and_false,or_false,Nat.succ_div,Nat.dvd_iff_mod_eq_zero]
    generalize n/2^j = q
    by_cases hit : (n+1)%2^j = 0 <;> simp [hit]
    omega
  unfold built
  have ne : u ≠ recent (n+1) j := fun a => eq (congrArg Prod.fst a)
  have same : u.1 < j+1 ↔ u.1 < j := by omega
  rw [same]
  simp only [ne,and_false,or_false]

theorem new (hj : j ≤ H) (a : fire n j) :
    built H n (j+1) (recent (n+1) j) ∧ ¬built H n j (recent (n+1) j) := by
  refine ⟨(stage hj).mpr (Or.inr ⟨a,rfl⟩),?_⟩
  simp only [built,complete,recent,Nat.succ_div,Nat.dvd_iff_mod_eq_zero,
    a, ite_true,Nat.add_sub_cancel,lt_self_iff_false,and_false,or_false,not_false_eq_true]

theorem children (a : built H n j u) (pos : 0 < u.1) :
    built H n j (left u) ∧ built H n j (right u) := by
  obtain ⟨_,mid,e⟩ := halves pos
  have lo : stop (left u) ≤ stop u := by
    rw [mid,← e,width]
    exact Nat.le_add_right _ _
  simp only [built,complete_iff] at a ⊢
  have hl : (left u).1 < u.1 := Nat.sub_lt pos Nat.one_pos
  have hr : (right u).1 < u.1 := hl
  omega

def amount (n h : ℕ) := n / 2^h * 2^h

theorem amount_step (n h : ℕ) :
    amount (n+1) h = amount n h + if fire n h then 2^h else 0 := by
  simp only [amount,Nat.succ_div,Nat.dvd_iff_mod_eq_zero,Nat.add_mul]
  unfold fire
  split <;> simp

end GMP.Near.Geo.Block
