import NR15.Tier.CnCandidate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strip
open NR53 Matrix Finset Skew Skew.Fan Rack Ordinary NR53.Force NR53.Force.Panel NR53.Force.Heavy
open scoped Classical
variable {F : Type} [Field F]
  {I : Type} {x : Heavy F} {y : Ids × Ids}
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F}
  {D : Fan I (Fin x.count) (Fin x.h)} {f : Fin x.p × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ} {k i n : ℕ}
  {J : Type*} {T : J → ℝ}


def choose (a b : Candidate) :=
  if a.2.1 && (!b.2.1 || a.1 ≤ b.1) then a else b

def Wins (a : Candidate) (u : ℕ) := a.2.1 = true ∧ a.1 ≤ u
theorem Wins.left {a b : Candidate} (h : Wins a n) : Wins (choose a b) n := by
  unfold choose
  split
  · exact h
  next e =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true,decide_eq_true_iff,
      h.1,true_and,not_or] at e
    exact ⟨(by simpa using e.1),(le_of_not_ge e.2).trans h.2⟩

theorem Wins.right {a b : Candidate} (h : Wins b n) : Wins (choose a b) n := by
  unfold choose
  split
  next e =>
    simp [h.1] at e
    exact ⟨e.1,e.2.trans h.2⟩
  exact h

def best (a : Candidate) (v : ℕ → Candidate) : ℕ → Candidate :=
  scan a fun k r => choose (v k) r

theorem selected (a : Candidate) (v : ℕ → Candidate) (n : ℕ) :
    best a v n = a ∨ ∃ j < n, best a v n = v j := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [show best a v (n+1) = choose (v n) (best a v n) from rfl,choose]
    split
    · exact .inr ⟨n,Nat.lt_succ_self n,rfl⟩
    exact ih.imp_right fun ⟨j,q,e⟩ => ⟨j,Nat.lt_succ_of_lt q,e⟩

theorem winner (a : Candidate) (v : ℕ → Candidate) (k : ℕ)
    (h : Wins a n ∨ ∃ j < k, Wins (v j) n) : Wins (best a v k) n := by
  induction k with
  | zero => simpa only [best,scan,Nat.not_lt_zero,false_and,exists_false,or_false] using h
  | succ k ih =>
    change Wins (choose (v k) (best a v k)) n
    rcases h with h|⟨j,q,r⟩
    · exact (ih (.inl h)).right
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ q) with e|e
    · exact Wins.left (e ▸ r)
    exact Wins.right (ih (.inr ⟨j,e,r⟩))

variable [DecidableEq F]
def outcome (x : Heavy F) := best (evaluate x (cols x)) (fun k => evaluate x (rows x k)) x.partsNo

def fast (x : Heavy F) := (outcome x).2

theorem from_slot (x : Heavy F) : ∃ y, Ranges x y ∧ outcome x = evaluate x y := by
  rcases selected (evaluate x (cols x)) (fun k => evaluate x (rows x k)) x.partsNo with u|⟨k,_,f⟩
  · exact ⟨_,colRange x,u⟩
  exact ⟨_,rowRange x k,f⟩

end NR15.Strip
