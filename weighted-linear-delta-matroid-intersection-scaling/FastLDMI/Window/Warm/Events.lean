import FastLDMI.Window.Warm.Handle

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
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {L : List (Signed V)} {k₀ : V → ℕ}

/-!
# Sorting the old ranks and cutoff requests in one pass

The keys are doubled ranks and odd markers immediately after the ranks.
Empty ranks are never traversed. Inactive axes have key zero.
-/

def event (z : Trace V) (k₀ : V → ℕ) : Signed V → ℤ
  | inl i => 2*z.stamp i
  | inr i => 2*k₀ i+1

structure Queue (z : Trace V) (k₀ : V → ℕ) (n : ℕ) (L : List (Signed V)) : Prop where
  nodup : L.Nodup
  order : L.Pairwise fun x y => event z k₀ x ≤ event z k₀ y
  remaining : ∀ j, z.on j → (inl j ∈ L ↔ n < z.stamp j)
  cutoff : ∀ j, inr j ∈ L → n ≤ max 1 (k₀ j)
  older : ∀ j, inr j ∉ L → ∀ i, inl i ∈ L → z.on i → k₀ j < z.stamp i

namespace Queue

omit [Fintype V] [DecidableEq V] in
theorem beginQ {w : List (Signed V)} (o : z.Ordered E) (a : Listed (event z k₀) (w : List (Signed V)) L)
    (b : w.Nodup) (c : ∀ j, j ∈ w) : Queue z k₀ 1 L :=
  ⟨a.1.nodup_iff.mpr b,a.2,fun j h => iff_of_true (a.1.mem_iff.mpr (c _)) (o.real _ h),
    fun _ _ => le_max_left _ _,fun _ h => (h (a.1.mem_iff.mpr (c _))).elim⟩

omit [Fintype V] [DecidableEq V] in
theorem discard (x : Queue z k₀ n (inl i::L)) (h : ¬z.on i) : Queue z k₀ n L := by
  refine ⟨(List.nodup_cons.mp x.nodup).2,(List.pairwise_cons.mp x.order).2,?_,
    fun j e => x.cutoff _ (List.mem_cons_of_mem _ e),?_⟩
  · intro j b
    have y : j ≠ i := fun e => h (e ▸ b)
    simpa [y] using x.remaining _ b
  intro j e k v a
  exact x.older _ (by simpa) _ (List.mem_cons_of_mem _ v) a

omit [Fintype V] [DecidableEq V] in
theorem marker (x : Queue z k₀ n (inr i::L)) : Queue z k₀ n L := by
  obtain ⟨w,l⟩ := List.pairwise_cons.mp x.order
  refine ⟨(List.nodup_cons.mp x.nodup).2,l,?_,
    fun j e => x.cutoff _ (List.mem_cons_of_mem _ e),?_⟩
  · intro j b; simpa using x.remaining _ b
  intro j e k v a
  by_cases t : j = i
  · subst j; have g := w _ v; rw [event,event] at g; omega
  exact x.older _ (by simp [t,e]) _ (List.mem_cons_of_mem _ v) a

theorem pick (x : Queue z k₀ n (inl i::L)) (h : z.on i) (o : z.Ordered E) :
    (C.plan z E).FirstUp n i ∧ Queue z k₀ (z.stamp i) L := by
  obtain ⟨u,v⟩ := List.nodup_cons.mp x.nodup
  obtain ⟨w,l⟩ := List.pairwise_cons.mp x.order
  have t := (x.remaining _ h).mp List.mem_cons_self
  have eq (j) (k : z.on j) : inl j ∈ L ↔ z.stamp i < z.stamp j := by
    constructor
    · intro m
      have g := w _ m
      rw [event,event] at g
      have r : z.stamp i ≠ z.stamp j := fun e => u ((o.unique _ _ h e).symm ▸ m)
      omega
    intro b
    exact (List.mem_cons.mp ((x.remaining j k).mpr (t.trans b))).resolve_left
      (fun y => b.ne (by rw [inl.inj y]))
  refine ⟨⟨h,t,?_⟩,v,l,eq,?_,?_⟩
  · intro j b e
    by_cases y : j = i
    · exact .inl y
    right
    exact le_of_not_gt fun k => e.not_gt ((eq j b).mp
      ((List.mem_cons.mp ((x.remaining _ b).mpr k)).resolve_left (fun g => y (inl.inj g))))
  · intro j m
    have y := w _ m
    rw [event,event] at y
    omega
  intro j e k m b
  exact x.older _ (by simpa) _ (List.mem_cons_of_mem _ m) b

end Queue

end
end FastLDMI.Gliding
