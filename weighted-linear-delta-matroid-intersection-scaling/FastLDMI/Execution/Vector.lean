import FastLDMI.Pulse.Core

/-!
# A table with its measured length

The source list need not carry a length. The vector traversal builds a
contiguous region from right to left and returns the count in its header.
Number the successive writes 0, 1, ... from the right end. Initial
contents of unused slots are arbitrary. A read through the opposite end
of the region is an ordinary array read at a relative index.
-/

namespace FastLDMI.Sized
open MM

structure Region (A : Type) where
  count : ℕ
  cell : ℕ → Option A

variable {A : Type}

def build (old : ℕ → Option A) : List A → Result (Region A)
  | [] => ⟨⟨0,old⟩,1+1+1+1⟩
  | a::as₀ =>
    let z := build old as₀
    let i := z.value.count
    ⟨⟨i+1,Function.update z.value.cell i (some a)⟩,1+1+1+1+1+1+1+z.cost⟩

theorem build_exact (old : ℕ → Option A) (l : List A) :
    (build old l).value.count = l.length ∧ (build old l).cost = (Pulse.vector l).time ∧
    (∀ i : Fin l.length, (build old l).value.cell (l.length-1-i.val) =
      some ((Pulse.vector l).val i)) ∧
    ∀ j, l.length ≤ j → (build old l).value.cell j = old j := by
  induction l with
  | nil =>
    refine ⟨rfl,rfl,?_,fun _ _ => rfl⟩
    exact fun i => Fin.elim0 i
  | cons a l ih =>
    obtain ⟨n,c,filled,rest⟩ := ih
    simp only [build,Pulse.vector,List.length_cons,n,c]
    refine ⟨trivial,trivial,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        have q : l.length + 1 - 1 - i.succ.val = l.length - 1 - i.val := by
          simp only [Fin.val_succ]
          omega
        have ne : l.length - 1 - i.val ≠ l.length := by omega
        rw [q,Function.update_of_ne ne]
        exact filled i
    · intro j h
      rw [Function.update_of_ne (by omega : j ≠ l.length)]
      exact rest j (by omega)

theorem header_exact (old : ℕ → Option A) (l : List A) :
    let r := build old l
    (Pulse.ref l.length).val = r.value.count ∧
      ((Pulse.vector l) >>= fun _ => Pulse.ref l.length).time = r.cost + 1 + 1 := by
  simp only [Pulse.ref_val,Pulse.bind_time,Pulse.ref_time,
    (build_exact old l).1,(build_exact old l).2.1,true_and]

end FastLDMI.Sized
