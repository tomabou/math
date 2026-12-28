import GMP.Time.Search.OrbitTally

/-!
# Extending a chronological prefix by one quiet tick or one union
-/

namespace GMP.Search.Orbit

open Mini

namespace Line

def jump (R S : Rel) := S = R ∨ ∃ x y, S = joinR R x y

def awake (p : Line) (i : ℕ) := p.born i ≤ p.last

def Next (p : Line) (S : Rel) (A : Pred) (q : Line) :=
  q.last = p.last+1 ∧ q.atTime q.last = S ∧
  (∀ t ≤ p.last, q.atTime t = p.atTime t) ∧
  (∀ i, p.awake i → q.born i = p.born i) ∧
  (∀ i, ¬p.awake i → p.last < q.born i) ∧ (∀ i, q.awake i ↔ A i)

variable {p q : Line} {R S : Rel} {A : Pred}

theorem tick (h : jump (p.atTime p.last) S) (e : Equivalence S)
    (fresh : ∀ i j, S i j → i ≠ j → A i) (m : ∀ i, p.awake i → A i) :
    ∃ q, Next p S A q := by
  classical
  let age (i : ℕ) := if p.awake i then p.born i else if A i then p.last+1 else p.last+2
  let states (t : ℕ) := if t ≤ p.last then p.atTime t else S
  have ready : ∀ i, age i ≤ p.last+1 ↔ A i := by
    intro i
    by_cases a : p.awake i
    · exact ⟨fun _ => m i a,fun _ => (ite_eq_left a : age i = p.born i).trans_le
        ((show p.born i ≤ p.last from a).trans (Nat.le_succ _))⟩
    by_cases r : A i <;> simp [age,a,r]
  have origin : states 0 = p.atTime 0 := ite_eq_left (Nat.zero_le _)
  have top : states (p.last+1) = S := ite_eq_right (Nat.not_succ_le_self _)
  have valid : ∀ t ≤ p.last+1, Equivalence (states t) := by
    intro t h
    by_cases u : t ≤ p.last
    · simpa only [states,ite_eq_left u] using p.equiv t u
    simpa only [states,ite_eq_right u] using e
  have step : ∀ t < p.last+1, jump (states t) (states (t+1)) := by
    intro t u
    by_cases q : t = p.last
    · subst t
      rw [top]
      simpa only [states,ite_eq_left le_rfl] using h
    have lt : t < p.last := by omega
    simpa only [states,ite_eq_left lt.le,ite_eq_left (show t+1 ≤ p.last from lt),jump]
      using p.move t lt
  have mature : ∀ t ≤ p.last+1, ∀ i j, states t i j → i ≠ j → age i ≤ t := by
    intro t u i j z n
    by_cases q : t = p.last+1
    · subst t
      rw [top] at z
      exact (ready i).mpr (fresh i j z n)
    have r : t ≤ p.last := by omega
    rw [show states t = p.atTime t from ite_eq_left r] at z
    have old := p.active _ r _ _ z n
    exact (ite_eq_left (show p.awake i from old.trans r) : age i = p.born i).trans_le old
  have bound : ∀ i, age i ≤ p.last+1+1 := by
    intro i
    have b := p.cap i
    unfold age
    split_ifs <;> omega
  let q : Line := ⟨p.last+1,states,age,by rw [origin]; exact p.zero,valid,step,mature,bound⟩
  refine ⟨q,rfl,top,fun _ h => ite_eq_left h,fun _ a => ite_eq_left a,?_,ready⟩
  intro i a
  change p.last < age i
  simp only [age,ite_eq_right a]
  split <;> omega

theorem Next.born (v : Next p S A q) {t : ℕ} (h : t ≤ p.last) (i : ℕ) :
    q.born i ≤ t ↔ p.born i ≤ t := by
  by_cases e : p.awake i
  · rw [v.2.2.2.1 i e]
  exact iff_of_false (not_le_of_gt (h.trans_lt (v.2.2.2.2.1 i e))) (fun q => e (q.trans h))

end Line

end GMP.Search.Orbit

