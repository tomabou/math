import GMP.Tour.History.CarryProof

/-!
# Amortized bound for adding one movement

No history of past updates is needed as a premise. Validity of the
completed cells and the scalar potential at the current date suffice.
-/

namespace GMP.Tour.History

open GMP.Cost

variable {L Q bits t : ℕ} {r : Times} {a : Store} {x : Atlas}

theorem Partial.complete (h : Partial L Q bits r t 0 a)
    (small : L ≤ 2^bits) (fit : (t+1)*Q ≤ 2^bits) (i : ℕ) (hi : i ≤ bits) :
    let z := loop i (step (L,bits,t+1)) (1,a)
    z.1.1 = 2^i ∧ Partial L Q bits r t i z.1.2 ∧
      z.2 + credit bits Q (t+1) i ≤ 1+i*account bits Q+credit bits Q t i := by
  induction i with
  | zero => exact ⟨rfl,h,by simp [credit]⟩
  | succ i ih =>
    obtain ⟨width,p,c₁⟩ := ih (by omega)
    obtain ⟨w,next,c₂⟩ := p.advance hi small fit
    rw [loop_succ]
    let z := loop i (step (L,bits,t+1)) (1,a)
    have same : z.1 = (2^i,z.1.2) := Prod.ext width rfl
    change ((step _ _ z.1).1.1 = _ ∧ Partial _ _ _ _ _ _ (step _ _ z.1).1.2 ∧
      z.2+(step _ _ z.1).2+2 + credit _ _ _ _ ≤ _)
    rw [same]
    refine ⟨w,next,?_⟩
    rw [credit_add,credit_add,Nat.succ_mul]
    dsimp only [z]
    omega

theorem Valid.extend (h : Valid L Q bits r t a)
    (move : Maps L (r t) (r (t+1)) x) (size : x.1.size ≤ Q)
    (small : L ≤ 2^bits) (fit : (t+1)*Q ≤ 2^bits) :
    let z := History.extend (L,bits,t+1) a x
    Valid L Q bits r (t+1) z.1 ∧
      z.2 + credit bits Q (t+1) bits ≤ budget bits Q+credit bits Q t bits := by
  obtain ⟨_,p,c⟩ := (h.start move size).complete small fit bits le_rfl
  refine ⟨p.finish,?_⟩
  simp only [History.extend,Cost.bind,appendCell,ret,budget]
  omega

end GMP.Tour.History
