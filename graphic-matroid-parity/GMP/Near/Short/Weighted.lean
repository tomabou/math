import GMP.Near.Short.Write

/-!
# Per-list loops with a telescoping price

Repeated scans through the entries of a list can be charged
against its interval. Zero-length lists pay only fixed overhead.
-/

namespace GMP.Near.Short

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

variable {X Y : Type} {v : X} {p : X × ℕ → Run Y} {n : X → ℕ}
    {m C : ℕ} {f : ℕ → ℕ}

theorem outer_loop (d : Y) (P : ℕ → Y → Prop) (mono : ∀ i < m, f i ≤ f (i+1))
    (price : ∀ i < m, P i (p (v,i)).1 ∧ (p (v,i)).2 ≤ C*(f (i+1)-f i+1)) :
    let y := loop m (fun i => stage p i v) (Array.replicate m d)
    Written y.1 m P ∧ y.2 ≤ 1+4*m+C*(f m+m) := by
  let H := fun t (a : Array Y) => a.size = m ∧ ∀ j < t, ∃ w, a[j]? = some w ∧ P j w
  have bound (t) (le : t ≤ m) :
      let y := loop t (fun i => stage p i v) (Array.replicate m d)
      H t y.1 ∧ y.2 ≤ 1+4*t+C*(f t+t) := by
    induction t with
    | zero =>
      simp only [loop_zero,H,Array.size_replicate]
      exact ⟨⟨trivial,by simp⟩,by omega⟩
    | succ i ih =>
      obtain ⟨prev,cost⟩ := ih (Nat.le_of_succ_le le)
      obtain ⟨ok,time⟩ := price i le
      rw [loop_succ]
      simp only [stage,Cost.bind,Cost.write]
      refine ⟨⟨Array.size_setIfInBounds.trans prev.1,?_⟩,?_⟩
      · intro j hj
        have lt := Nat.lt_of_lt_of_eq le prev.1.symm
        by_cases eq : i = j
        · subst j
          exact ⟨_,by simp [lt],ok⟩
        simpa [eq] using prev.2 j (by omega)
      rw [Nat.mul_add,Nat.mul_sub] at time
      rw [Nat.mul_add] at cost
      rw [Nat.mul_add C,Nat.mul_succ C]
      have := Nat.mul_le_mul_left C (mono i le)
      omega
  obtain ⟨⟨len,done⟩,time⟩ := bound m le_rfl
  exact ⟨⟨len,done⟩,time⟩

theorem weighted_spec (d : Y) (len : Formula Bit n) (p : X × ℕ → Run Y) :
    ∃ D, ∀ v (P : ℕ → Y → Prop) (f : ℕ → ℕ) C,
    (∀ i < n v, f i ≤ f (i+1)) →
    (∀ i < n v, P i (p (v,i)).1 ∧ (p (v,i)).2 ≤ C*(f (i+1)-f i+1)) →
    let y := produce d len p v
    Written y.1 (n v) P ∧ y.2 ≤ D+7*n v+C*(f (n v)+n v) := by
  obtain ⟨D,b⟩ := len.bounded
  refine ⟨D+4,?_⟩
  intro v P f C mono price
  obtain ⟨done,time⟩ := outer_loop d P mono price
  have := b v
  simp only [produce,Cost.bind,len.value,cells,alloc]
  exact ⟨done,by omega⟩

end GMP.Near.Short
