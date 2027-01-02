import NR15.Root.Spread

/-! Heap intervals work for every positive number of leaves, with no
power-of-two rounding. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run Finset
variable {p q v w B : ℕ} {s : Shape}

def Above (v p : ℕ) := ∃ k : ℕ, 2^k*v ≤ p ∧ p < 2^k*(v+1)

theorem Above.self (v : ℕ) : Above v v := ⟨0,by simp⟩

theorem Above.root (p : ℕ) (h : 0 < p) : Above 1 p := by
  refine ⟨Nat.log 2 p, by simpa using Nat.pow_log_le_self 2 h.ne',?_⟩
  rw [show 1+1 = 2 from rfl,← pow_succ]
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem Above.last (m : p ∈ Ico B (2*B)) (d : B ≤ v) (g : Above v p) : p = v := by
  obtain ⟨k,r,s⟩ := g
  cases k with
  | zero => simp at r s; omega
  | succ k =>
    have h : 2 ≤ 2^(k+1) := Nat.le_self_pow (by omega) _
    have t := Nat.mul_le_mul h d
    rw [mem_Ico] at m
    omega

theorem Above.branch (m : v < p) :
    Above v p ↔ Above (2*v) p ∨ Above (2*v+1) p := by
  constructor
  · rintro ⟨k,h,q⟩
    cases k with
    | zero => simp at q; omega
    | succ k =>
      rw [pow_succ,mul_assoc] at h q
      by_cases e : p < 2^k*(2*v+1)
      · exact Or.inl ⟨_,h,e⟩
      exact Or.inr ⟨k,le_of_not_gt e,by convert q using 2⟩
  rintro (⟨k,h,q⟩|⟨k,h,q⟩)
  · refine ⟨k+1,by rw [pow_succ,mul_assoc]; exact h,?_⟩
    rw [pow_succ,mul_assoc]
    exact q.trans_le (Nat.mul_le_mul_left _ (by omega))
  refine ⟨k+1,?_,?_⟩
  · rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (by omega : 2*v ≤ 2*v+1)).trans h
  rw [pow_succ,mul_assoc]
  convert q using 2

theorem Above.apart (h : 0 < v) (l : Above (2*v) p) (r : Above (2*v+1) p) : False := by
  obtain ⟨j,h₁,h₂⟩ := l
  obtain ⟨k,x,y⟩ := r
  by_cases d : j ≤ k
  · have w := Nat.mul_le_mul_right (2*v+1) (Nat.pow_le_pow_right (by decide : 0 < 2) d)
    omega
  have w := Nat.mul_le_mul_right (2*v) (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k+1 ≤ j by omega))
  rw [pow_succ,mul_assoc] at w
  have t := Nat.mul_le_mul_left (2^k) (by omega : 2*v+1+1 ≤ 2*(2*v))
  omega

open Classical in
def part (s : Shape) (v : ℕ) : Finset ℕ :=
  ((Ico s.1 (2*s.1)).filter (fun p => Above v p)).biUnion fun p => leaf (s.2 p)

@[simp] theorem mem_part : w ∈ part s v ↔
    ∃ p ∈ Ico s.1 (2*s.1), Above v p ∧ s.2 p = w+1 := by
  classical
  simp only [part,mem_biUnion,mem_filter,leaf]
  constructor
  · rintro ⟨p,⟨m,h⟩,n⟩
    refine ⟨p,m,h,?_⟩
    split at n
    · simp at n
    rw [mem_singleton] at n
    omega
  rintro ⟨p,m,h,r⟩
  exact ⟨p,⟨m,h⟩,by simp [r]⟩

def ProperShape (s : Shape) :=
  0 < s.1 ∧ ∀ p ∈ Ico s.1 (2*s.1), ∀ q ∈ Ico s.1 (2*s.1), s.2 p = s.2 q → s.2 q ≠ 0 → p = q

theorem ProperShape.valid (d : ProperShape s) : Valid s (part s) := by
  refine ⟨d.1,?_,?_,?_⟩
  · intro v m h
    have a : v ∈ Ico s.1 (2*s.1) := mem_Ico.mpr ⟨h,(mem_Ico.mp m).2⟩
    ext y
    rw [mem_part]
    constructor
    · rintro ⟨p,t,g,c⟩
      rw [g.last t h] at c
      simp [leaf,c]
    intro e
    refine ⟨_,a,.self _,?_⟩
    unfold leaf at e
    split at e
    · simp at e
    rw [mem_singleton] at e
    omega
  · intro v _ h
    ext y
    rw [mem_union,mem_part,mem_part,mem_part]
    constructor
    · rintro ⟨p,t,g,c⟩
      rcases (Above.branch (h.trans_le (mem_Ico.mp t).1)).mp g with l|r
      · exact Or.inl ⟨p,t,l,c⟩
      exact Or.inr ⟨p,t,r,c⟩
    rintro (⟨p,t,g,c⟩|⟨p,t,g,c⟩)
    · exact ⟨p,t,(Above.branch (h.trans_le (mem_Ico.mp t).1)).mpr (.inl g),c⟩
    exact ⟨p,t,(Above.branch (h.trans_le (mem_Ico.mp t).1)).mpr (.inr g),c⟩
  intro v m _
  rw [disjoint_left]
  intro y l r
  obtain ⟨p,t,g,c⟩ := mem_part.mp l
  obtain ⟨q,a,w,e⟩ := mem_part.mp r
  obtain rfl := d.2 _ t _ a (c.trans e.symm) (by omega)
  exact Above.apart (mem_Ico.mp m).1 g w

end NR15.Root.DNS.RangeCheck
