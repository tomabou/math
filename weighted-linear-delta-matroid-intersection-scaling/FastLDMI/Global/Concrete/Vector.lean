import FastLDMI.Pulse.Core

/-! # Copying a linked list and its length into consecutive addresses -/

namespace FastLDMI.Pulse.Consecutive
noncomputable section


/-- A cursor and a partially occupied table. The input cells at addresses
below the cursor may already hold unrelated data. -/
structure Sheet (A : Type) where
  next : ℕ
  cell : ℕ → Option A

variable {A : Type}

/-- Each iteration tests the tag, reads the element and successor, does
one store, increments the cursor and passes the updated cursor and array.
The final step reads the tag and returns the cursor and array handles. -/
def write : List A → ℕ → (ℕ → Option A) → MM.Result (Sheet A)
  | [],k,x => ⟨⟨k,x⟩,1+1+1+1⟩
  | a::l,k,x =>
    let y := Function.update x k (some a)
    let z := write l (k+1) y
    ⟨z.value,1+1+1+1+1+1+1+z.cost⟩

theorem write_spec (l : List A) (k : ℕ) (x : ℕ → Option A) :
    (write l k x).cost = (Pulse.vector l).time ∧
    (write l k x).value.next = k + l.length ∧
    (∀ j, j < k → (write l k x).value.cell j = x j) ∧
    ∀ i : Fin l.length,
      (write l k x).value.cell (k+i.val) = some ((Pulse.vector l).val i) := by
  induction l generalizing k x with
  | nil => exact ⟨rfl,rfl,fun _ _ => rfl,fun i => Fin.elim0 i⟩
  | cons a l ih =>
    obtain ⟨c,s,b,d⟩ := ih (k+1) (Function.update x k (some a))
    simp only [write,Pulse.vector,List.length_cons]
    refine ⟨by rw [c],by rw [s]; omega,?_,?_⟩
    · intro j h
      rw [b j (by omega),Function.update_of_ne (Nat.ne_of_lt h)]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero,Nat.add_zero,Fin.cons_zero]
        rw [b k (by omega),Function.update_self]
      · simp only [Fin.val_succ,Fin.cons_succ]
        rw [show k+(j.val+1) = k+1+j.val by omega]
        exact d j

/-- The length field and all public slots are obtained together at the
clock of `Pulse.vector`. No fresh traversal is needed for the length. -/
theorem exact (l : List A) (x : ℕ → Option A) :
    let t := write l 0 x
    t.cost = (Pulse.vector l).time ∧ t.value.next = l.length ∧
      ∀ i : Fin l.length, t.value.cell i.val = some ((Pulse.vector l).val i) := by
  obtain ⟨c,s,_,d⟩ := write_spec l 0 x
  exact ⟨c,by simpa using s,by simpa using d⟩

end
end FastLDMI.Pulse.Consecutive
