import FastLDMI.Window.Warm.Extend

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}

namespace Roster

def supply (F : Roster V K) (n : ℕ) (j : V) :=
  ∃ i, F.active i ∧ F.stamp i ≤ n ∧ j ∈ F.grant i

def Cover (F : Roster V K) (n : ℕ) (P : Finset V) := ∀ j, j ∈ P ↔ F.supply n j

def Produced (F : Roster V K) (s : State V K) (g : V → ℕ) :=
  ∀ i, 0 < s.stamp i → ∀ j, s.vector i j ≠ 0 → F.supply (g i) j

structure FirstUp (F : Roster V K) (n : ℕ) (i : V) : Prop where
  active : F.active i
  higher : n < F.stamp i
  past : ∀ j, F.active j → F.stamp j ≤ F.stamp i → j = i ∨ F.stamp j ≤ n

structure Phase (F : Roster V K) (s : State V K) (n : ℕ) (P : Finset V)
    (g : V → ℕ) (r : V → V) : Prop extends F.Stage s n g r where
  cover : F.Cover n P
  made : F.Produced s g

omit [Fintype V] [DecidableEq V] [Field K] in
theorem Cover.enabled (h : F.Cover n P) : F.Enabled P n :=
  fun i a m j v => (h j).mpr ⟨i,a,m,v⟩

omit [Fintype V] [Field K] in
theorem Cover.grow (h : F.Cover n P) (a : F.FirstUp n i) :
    F.Cover (F.stamp i) (P ∪ F.grant i) := by
  intro j
  rw [mem_union,h]
  refine ⟨?_,?_⟩
  · rintro (⟨t,k,q,y⟩|y)
    · exact ⟨t,k,q.trans a.higher.le,y⟩
    exact ⟨i,a.active,le_rfl,y⟩
  rintro ⟨t,k,q,y⟩
  rcases a.past _ k q with rfl|w
  · exact .inr y
  exact .inl ⟨t,k,w,y⟩

theorem Cover.support (h : F.Cover n P) (u : Settled M s P)
    (a : 0 < s.stamp i) (e : s.vector i j ≠ 0) : F.supply n j := by
  by_cases x : j = i
  · rw [x]; exact (h _).mp (u.lead _ a)
  by_cases y : j = s.side i
  · rw [y]; exact (h _).mp (u.side _ a)
  exact (e (by simp [State.vector,Scan.col,x,y])).elim

theorem Produced.read (h : F.Produced s g) (p : F.Ready D)
    (a : 0 < s.stamp i) (e : s.readout (F.read j) i ≠ 0) : F.active j ∧ F.stamp j ≤ g i := by
  by_contra y
  apply e
  rw [State.readout,← State.vector_dot]
  apply Finset.sum_eq_zero
  intro l _
  by_cases k : s.vector i l = 0
  · exact mul_eq_zero_of_right _ k
  obtain ⟨t,m,b,v⟩ := h i a l k
  exact mul_eq_zero_of_left (p.assigned t m l v j (fun e => y (e.symm ▸ (show F.active t ∧ _ from ⟨m,b⟩)))) _

theorem initial [DecidableEq K] (p : F.Ready D) (g : V → ℕ) (r : V → V) :
    F.Phase (Scan.initial D) 1 ∅ g r := by
  have x (j) (k : F.active j) (h : F.stamp j ≤ 1) : False := (p.real j k).not_ge h
  refine ⟨⟨le_rfl,?_,?_,fun _ a => (Nat.lt_irrefl 0 a).elim,fun _ a h => (x _ a h).elim,
    fun _ a h => (x _ a h).elim,fun _ a h => (x _ a h).elim,fun _ a h => (x _ a h).elim⟩,
    fun _ => iff_of_false (notMem_empty _) (by rintro ⟨i,a,m,_⟩;exact x _ a m),
    fun _ a => (Nat.lt_irrefl 0 a).elim⟩
  · rintro (_|i) y
    · exact le_rfl
    exact (Nat.lt_irrefl 0 y).elim
  rintro (_|i) (_|j) e a m
  · exact le_rfl
  · exact (Nat.lt_irrefl 0 a).elim
  · exact (Nat.lt_irrefl 0 e).elim
  exact (Nat.lt_irrefl 0 e).elim

end Roster

end
end FastLDMI.Gliding
