import Rank2.Internal.AuditCompile
import Mathlib.Data.Fintype.Card

/-! Counting inputs on which an execution depends. One test consumes
one register, one binary operation replaces one demanded register by
at most two. Thus a path of work w ending in a scalar-independent
label can depend on at most w input entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Tree

variable {n : ℕ}

def tails (D : Finset (Fin (n+1))) := Finset.univ.filter fun i : Fin n => i.succ ∈ D

@[simp] theorem mem_tails {D : Finset (Fin (n+1))} {i : Fin n} :
    i ∈ tails D ↔ i.succ ∈ D := by simp [tails]

theorem tails_erase (D : Finset (Fin (n+1))) : (tails D).card ≤ (D.erase 0).card := by
  apply Finset.card_le_card_of_injOn Fin.succ _ (Fin.succ_injective n).injOn
  intro i hi
  exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i,mem_tails.mp hi⟩

theorem tails_le (D : Finset (Fin (n+1))) : (tails D).card ≤ D.card :=
  (tails_erase D).trans (Finset.card_le_card (Finset.erase_subset _ _))

theorem tails_lt {D : Finset (Fin (n+1))} (h : 0 ∈ D) : (tails D).card < D.card :=
  (Nat.succ_le_succ (tails_erase D)).trans_eq (Finset.card_erase_add_one h)

variable {K V : Type}

def Agree (D : Finset (Fin n)) (x y : Fin n → K) := ∀ i ∈ D, y i = x i

theorem agree_attach {D : Finset (Fin (n+1))} {x y : Fin n → K}
    (h : Agree (tails D) x y) {u v : K} (ht : 0 ∈ D → v = u) :
    Agree D (attach u x) (attach v y) := by
  intro i hi
  cases i using Fin.cases with
  | zero => exact ht hi
  | succ i => simp only [attach_succ]; exact h i (mem_tails.mpr hi)

variable [Field K] [DecidableEq K]

theorem footprint (t : Tree (Addr V) n) (h : K → ℕ) (x : Fin n → K) :
    ∃ D : Finset (Fin n), D.card ≤ (t.run h x).work ∧
      ∀ y, Agree D x y → (t.run h y).val = (t.run h x).val := by
  induction t with
  | ret a => exact ⟨∅,Nat.zero_le _,fun _ _ => rfl⟩
  | literal b t ih =>
    let z : K := if b then 1 else 0
    obtain ⟨D,hD,he⟩ := ih (attach z x)
    exact ⟨tails D,(tails_le D).trans (hD.trans (Nat.le_add_left ..)),
      fun _ hy => he _ (agree_attach hy (fun _ => rfl))⟩
  | binary o i j t ih =>
    obtain ⟨D,hD,he⟩ := ih (attach (o.eval (x i) (x j)) x)
    rw [run,Run.bind_work]
    by_cases hz : 0 ∈ D
    · refine ⟨insert i (insert j (tails D)),?_,?_⟩
      · have hu := tails_lt hz
        have ho : 0 < o.cost := by cases o <;> decide
        have hv := Finset.card_insert_le j (tails D)
        have hw := Finset.card_insert_le i (insert j (tails D))
        simp only [Run.step]
        omega
      intro y hy
      rw [run,Run.bind_val,Run.bind_val]
      apply he
      apply agree_attach (fun k hk => hy k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)))
      intro _
      simp only [Run.step,hy i (Finset.mem_insert_self ..),
        hy j (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))]
    refine ⟨tails D,(tails_le D).trans (hD.trans (Nat.le_add_left ..)),?_⟩
    intro y hy
    rw [run,Run.bind_val,Run.bind_val]
    exact he _ (agree_attach hy (fun h => (hz h).elim))
  | split i t u it iu =>
    by_cases h0 : x i = 0
    · obtain ⟨D,hD,he⟩ := it x
      refine ⟨insert i D,?_,?_⟩
      · simp [run,Run.step,h0]
        exact (Finset.card_insert_le ..).trans (by omega)
      intro y hy
      simpa [run,Run.step,h0,hy i (Finset.mem_insert_self ..)] using
        he y (fun j hj => hy j (Finset.mem_insert_of_mem hj))
    obtain ⟨D,hD,he⟩ := iu x
    refine ⟨insert i D,?_,?_⟩
    · simp [run,Run.step,h0]
      exact (Finset.card_insert_le ..).trans (by omega)
    intro y hy
    simpa [run,Run.step,h0,hy i (Finset.mem_insert_self ..)] using
      he y (fun j hj => hy j (Finset.mem_insert_of_mem hj))

/-- Sensitivity of a discrete result at a single input. All neighboring
inputs used here may be chosen inside the problem promise. -/
theorem sensitive (t : Tree (Addr V) n) (h : K → ℕ) (x : Fin n → K)
    (hf : ∀ i : Fin n, ∃ y, (∀ j, j ≠ i → y j = x j) ∧ (t.run h y).val ≠ (t.run h x).val) :
    n ≤ (t.run h x).work := by
  obtain ⟨D,hD,he⟩ := footprint t h x
  have hh : D = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨y,hy,hn⟩ := hf i
    by_contra hi
    exact hn (he y (fun j hj => hy _ (fun e => hi (e ▸ hj))))
  simpa [hh] using hD

end Rank2.Audit.Tree
