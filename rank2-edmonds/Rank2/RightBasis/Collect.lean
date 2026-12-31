import Rank2.Machine

/-! A single loop fills a fresh, known-length vector. The buffer is
extended at the next free position, and no previous version is reused. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Run
variable {α : Type} {n w b : ℕ}

def fill (f : Fin n → Run α) : (t : ℕ) → t ≤ n → Run (Vector α t)
  | 0, _ => .step #v[] 2
  | t+1, ht =>
    (fill f t (Nat.le_of_succ_le ht)).bind fun v =>
      (f ⟨t,ht⟩).bind fun x => .step (v.push x) 5

def collect {n : ℕ} (f : Fin n → Run α) : Run (Vector α n) := fill f n le_rfl

theorem filled {f : Fin n → Run α} {v : Fin n → α}
    (h : ∀ i, Meets (f i) (v i) w b) (t : ℕ) (ht : t ≤ n) :
    Meets (fill f t ht) (Vector.ofFn (fun i => v (Fin.castLE ht i))) (2+t*(w+5)) b := by
  induction t with
  | zero => exact ⟨rfl,by rw [Nat.zero_mul];exact le_rfl,Nat.zero_le _⟩
  | succ t ih =>
    rw [fill,Vector.ofFn_succ]
    have hs (u : Vector α t) :
        Meets (Run.step (u.push (v ⟨t,ht⟩)) 5) (u.push (v ⟨t,ht⟩)) 5 b :=
      ⟨rfl,le_rfl,Nat.zero_le _⟩
    refine Meets.weaken (Meets.bind (ih (Nat.le_of_succ_le ht))
      (Meets.bind (h ⟨t,ht⟩) (hs _))) (by rw [Nat.succ_mul];omega) (by simp)

theorem collected {f : Fin n → Run α} {v : Fin n → α}
    (h : ∀ i, Meets (f i) (v i) w b) :
    Meets (collect f) (Vector.ofFn v) (2+n*(w+5)) b :=
  filled h _ le_rfl

@[simp] theorem ofFn_at (v : Fin n → α) (i : Fin n) :
    (Vector.ofFn v).get i = v i := Vector.getElem_ofFn i.isLt

end Rank2.RightBasis
