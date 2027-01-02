import NR15.Root.Layers

/-! Component semantics of the persistent inner forest. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}

def Closed (E : I → Finset I) (T S : Finset I) :=
  ∀ i ∈ T, i ∈ S → E i ∩ T ⊆ S
def Clean (E : I → Finset I) (T : Finset I) (e : I → ℕ) (r : Mem ℕ) :=
  ∀ S, Closed E T S → ∀ i ∈ S, ∀ j, r (e j) = r (e i) → j ∈ S
def Joined (E : I → Finset I) (T : Finset I) (e : I → ℕ) (r : Mem ℕ) :=
  ∀ i ∈ T, ∀ j ∈ E i ∩ T, r (e i) = r (e j)
def pending (E : I → Finset I) (A : Finset I) (e : I → ℕ) (r : Mem ℕ) (k : ℕ) :=
  (rim E A).filter (fun j => ∃ i ∈ fib e r k, i ∈ core E A ∧ i ∈ E j)

theorem Clean.lift (p : Clean E T e r) (s : T ⊆ A) : Clean E A e r :=
  fun S g => p S (fun _ m t _ u => g _ (s m) t (mem_inter.mpr
    ⟨(mem_inter.mp u).1,s (mem_inter.mp u).2⟩))

theorem Clean.singleton (p : Clean E T e r) (h : i ∉ T) : fib e r (r (e i)) = {i} := by
  have d : Closed E T {i} := by rintro j m g; obtain rfl := mem_singleton.mp g; contradiction
  exact Subset.antisymm (fun j y => p _ d i (mem_singleton_self _) j (mem_fib.mp y))
    (singleton_subset_iff.mpr (mem_fib.mpr rfl))

theorem Clean.contained (p : Clean E T e r) (g : i ∈ T) : fib e r (r (e i)) ⊆ T := by
  have h : Closed E T T := fun _ _ _ => inter_subset_right
  exact fun _ m => p _ h _ g _ (mem_fib.mp m)

theorem Clean.closed (p : Clean (edges K δ) (core (edges K δ) A) e r)
    (d : Links L δ) (k : ℕ) : (sparseTrial K L A).Forces (fib e r k) (fib e r k) := by
  intro S h i m l j c
  exact p S (fun _ y z => inter_subset_left.trans (forces d h y z)) i l j
    ((mem_fib.mp c).trans (mem_fib.mp m).symm)

theorem interior (p : Clean (edges K δ) (core (edges K δ) A) e r)
    (d : Links L δ) (s : Symmetric (edges K δ))
    (z : Joined (edges K δ) (core (edges K δ) A) e r)
    (g : i ∈ core (edges K δ) A) {m : Stack}
    (u : Stack.Names e m (pending (edges K δ) A e r (r (e i)))) :
    Cell.Good (sparseTrial K L A) δ e (fib e r (r (e i))) (true,0,m) := by
  let C := fib e r (r (e i))
  let M := pending (edges K δ) A e r (r (e i))
  have a : C ⊆ core (edges K δ) A := p.contained g
  have y := p.closed d (r (e i))
  have b (j) (h : j ∈ C) : edges K δ j ⊆ C ∪ M := by
    intro k t
    by_cases v : k ∈ core (edges K δ) A
    · exact mem_union_left _ (mem_fib.mpr
        ((z _ (a h) k (mem_inter.mpr ⟨t,v⟩)).symm.trans (mem_fib.mp h)))
    have m₁ : k ∈ A := (mem_core.mp (a h)).2 t
    have m₂ : k ∈ rim (edges K δ) A := Classical.byContradiction
      fun q => v (mem_sdiff.mpr ⟨m₁,q⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m₂,j,h,a h,s _ _ t⟩)
  refine ⟨none,rfl,M,⟨⟨i,mem_fib.mpr rfl⟩,fun _ e => (by cases e),y,?_,fun _ _ _ => rfl,?_⟩,
    u,fun _ j h _ t => b _ h (mem_union_right _ t)⟩
  · intro S h j m w k q
    obtain ⟨_,l,t,v,r⟩ := mem_filter.mp q
    exact forces d h v (y S h _ m w t) (s _ _ r)
  intro h j m
  refine ⟨0,fun l r n => ?_⟩
  rw [zero_mul]
  by_contra e
  exact (mem_union.mp (b _ m (mem_union_left _ (mem_hits.mpr e)))).elim r n

end NR15.Root.DNS.Layers
