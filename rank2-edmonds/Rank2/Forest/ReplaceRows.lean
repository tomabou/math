import Rank2.Rules

/-! Sparse updates indexed by their input slots. Every touched row is
written at its supplied destination. No searches for an inverse map are
needed on the untouched rows. -/
set_option autoImplicit false
namespace Rank2.Forest.ReplaceRows

open Code Run

variable {A B : Wire} {I J K : Type} [Fintype J] [DecidableEq J]
    [Field K] [DecidableEq K] {x : A K} {h : K → ℕ} {w t : ℕ}
    {p : Code A (Table J B)} {q : I → Code A B} {u v : J → B K} {e : I → J}

def writeRows (e : I → J) (p : Code A (Table J B)) (q : I → Code A B) :
    List I → Code A (Table J B)
  | [] => p
  | i::l => .write (writeRows e p q l) (.addr (e i)) (q i)

def cover (e : I → J) (u v : J → B K) : List I → J → B K
  | [] => u
  | i::l => Function.update (cover e u v l) (e i) (v (e i))

theorem rows_ok (hp : Meets (p.run h x) u 0 t)
    (hq : ∀ i, Meets ((q i).run h x) (v (e i)) w t) (l : List I) :
    Meets ((writeRows e p q l).run h x) (cover e u v l) (l.length*(w+2)) t := by
  induction l with
  | nil => simpa [writeRows,cover] using hp
  | cons i l ih =>
    rw [writeRows,cover,List.length_cons,Nat.succ_mul]
    simp only [Meets,Code.run,Run.bind_val,Run.bind_work,Run.bind_peak,Run.step,
      ih.1,(hq i).1,Nat.zero_max,Nat.max_zero,true_and]
    exact ⟨by have := ih.2.1; have := (hq i).2.1; omega,max_le ih.2.2 (hq i).2.2⟩

omit [Fintype J] [Field K] [DecidableEq K] in
theorem covers (l : List I) (j : J) :
    cover e u v l j = if (l.map e).contains j then v j else u j := by
  induction l with
  | nil => simp [cover]
  | cons i l ih =>
    by_cases he : j = e i
    · simp [cover,he]
    rw [cover,Function.update_of_ne he,ih]
    simp [he]

variable {n : ℕ}

def replace (e : Fin n → J) (p : Code A (Table J B)) (q : Fin n → Code A B) :
    Code A (Table J B) := writeRows e p q (List.finRange n)

theorem replaced {e : Fin n → J} {q : Fin n → Code A B} (hp : Meets (p.run h x) u 0 t)
    (hq : ∀ i, Meets ((q i).run h x) (v (e i)) w t)
    (hv : ∀ j, j ∉ Set.range e → v j = u j) :
    Meets ((replace e p q).run h x) v (n*(w+2)) t := by
  have hr := rows_ok hp hq (List.finRange n)
  have he : cover e u v (List.finRange n) = v := by
    funext j
    rw [covers]
    split
    · rfl
    · next h =>
      exact (hv _ (by
        rintro ⟨i,rfl⟩
        exact h (by simp))).symm
  rw [List.length_finRange,he] at hr
  exact hr

end Rank2.Forest.ReplaceRows
