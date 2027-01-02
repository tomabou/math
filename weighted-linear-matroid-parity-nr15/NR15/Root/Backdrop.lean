import NR15.Root.PrunedRows

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

def keep (Y : Finset ℕ) (A : Columns F) := Y.filter fun i => A i 1 ≠ 0

structure Backdrop (R V X Y N : Finset ℕ) (A : Columns F) : Prop where
  dag : Triangle R V A
  past : ∀ i ∈ V, 1 < i
  shell : R = Symbol.shell V
  part : V = X ∪ Y
  disj : Disjoint X Y
  sub : X ⊆ N
  normal : ∀ i ∈ N, Present (Symbol.normal X) (A i)
  upper : ∀ i ∈ N, ∀ j ∈ X, i ≤ j → A i j = 0
  lone : ∀ i ∈ Y, ∀ j ∈ R, j ≠ 1 → A i j = 0

variable (t : Backdrop R V X Y N A)
include t

theorem Backdrop.zero : (0:ℕ) ∉ V := fun q => (by decide : ¬ 1 < 0) (t.past 0 q)
theorem Backdrop.one : (1:ℕ) ∉ V := fun q => (t.past 1 q).false
theorem Backdrop.keep : X ∪ Symbol.keep Y A ⊆ V := by
  rw [t.part]
  exact union_subset_union (Subset.refl _) (filter_subset ..)

theorem Backdrop.pruning :
    Pruning R V (Symbol.shell (X ∪ Symbol.keep Y A)) (X ∪ Symbol.keep Y A) A := by
  refine ⟨t.keep,?_,?_⟩
  · ext i
    have a := t.one
    have b := t.zero
    have d := t.keep
    rw [t.shell]
    simp only [mem_sdiff,Symbol.shell,Symbol.normal,mem_insert]
    grind
  intro i m n j p
  have u := (mem_union.mp (t.part ▸ m : i ∈ X ∪ Y)).resolve_left (fun h => n (mem_union_left _ h))
  by_cases d : j = 1
  · subst j
    exact Classical.byContradiction fun q => n (mem_union_right _ (mem_filter.mpr ⟨u,q⟩))
  exact t.lone _ u _ p d

theorem Backdrop.scene : Scene (Symbol.shell (X ∪ Symbol.keep Y A))
    (X ∪ Symbol.keep Y A) X (Symbol.keep Y A) A := by
  have g := t.pruning
  have v := t.keep
  refine ⟨⟨?_,fun _ m _ n => t.dag _ (v m) _ (g.rows n),?_,?_⟩,
    fun m => t.zero (v m),fun m => t.one (v m),rfl,rfl,
    t.disj.mono_right (filter_subset ..),fun _ y => t.normal _ (t.sub y),
    fun _ m _ n => t.lone _ (mem_filter.mp m).1 _ (g.rows n)⟩
  · exact fun _ m => mem_insert_of_mem (mem_insert_of_mem m)
  · intro j m
    rcases mem_union.mp m with h|h
    · obtain ⟨i,m,w⟩ := t.normal _ (t.sub h)
      exact ⟨i,mem_insert_of_mem (insert_subset_insert (a:=0)
        (subset_union_left : X ⊆ X ∪ Symbol.keep Y A) m),w⟩
    exact ⟨1,mem_insert_self ..,(mem_filter.mp h).2⟩
  intro i m p j n
  rcases mem_insert.mp m with rfl|h
  · exact t.past _ (v n)
  rcases mem_insert.mp h with rfl|q
  · exact (show 0 < 1 by decide).trans (t.past _ (v n))
  exact (p q).elim

theorem Backdrop.initial :
    Registry (Symbol.shell (X ∪ Symbol.keep Y A))
      (X ∪ Symbol.keep Y A) X (Symbol.keep Y A) N A id :=
  ⟨Heads.id _,t.scene,t.sub,t.normal,t.upper,fun _ _ => ⟨1,Line.refl _ _ _⟩⟩

end Symbol
end NR15.Root.Flag
