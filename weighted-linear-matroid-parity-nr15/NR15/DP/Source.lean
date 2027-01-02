import NR15.DP.Pivot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

def Ordered (R V : Finset ℕ) : Prop := ∀ i ∈ R, i ∉ V → ∀ j ∈ V, i < j

def Peak (R : Finset ℕ) (a : Col F) (i : ℕ) : Prop :=
  i ∈ R ∧ a i ≠ 0 ∧ ∀ j ∈ R, i < j → a j = 0

theorem Present.peak (p : Present R a) : ∃ i, Peak R a i := by
  classical
  let D := R.filter (fun j => a j ≠ 0)
  have h : D.Nonempty := p.imp fun i e => mem_filter.mpr e
  exact ⟨_,(mem_filter.mp (D.max'_mem h)).1,(mem_filter.mp (D.max'_mem h)).2,
    fun i hi l => by_contra fun ne => l.not_ge (D.le_max' i (mem_filter.mpr ⟨hi,ne⟩))⟩

theorem not_present : ¬ Present R a ↔ Vanish R a := by
  simp [Present,Vanish]

theorem Peak.le (u : Peak R a i) (hj : j ∈ R) (ne : a j ≠ 0) : j ≤ i :=
  le_of_not_gt fun h => ne (u.2.2 _ hj h)

theorem Ends.sources (e : Ends R a b i) (g : Triangle R V A) (or : Ordered R V)
    (hr : i ∈ R) (ni : i ∉ V) (h : Pair V A a b P) (sub : P ⊆ R) :
    P.card = 2 := by
  have l := h.below g sub (i:=i+1) e
  have t : P \ V = P := by
    ext j
    rw [mem_sdiff]
    exact ⟨And.left, fun w => ⟨w,fun v => (Nat.le_of_lt_succ (l j w)).not_gt
      (or _ hr ni _ v)⟩⟩
  rw [← t,h.two]

theorem source_pair (hr : i ∈ R) (ni : i ∉ V) (nj : j ∉ V)
    (v : a i ≠ 0) (z : b i = 0) (w : b j ≠ 0) :
    Pair V A a b {i,j} := by
  have ne : i ≠ j := fun e => w (e ▸ z)
  have eq : ({i,j} : Finset ℕ) \ V = {i,j} := by
    ext k
    rw [mem_sdiff]
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    rcases mem_insert.mp h with rfl | h'
    · exact ni
    rwa [mem_singleton.mp h']
  refine ⟨by simp [eq,ne],?_⟩
  intro x _ u t k hk
  simp only [read,sum_insert (show i ∉ ({j} : Finset ℕ) by simp [ne]),sum_singleton,
    z,mul_zero,zero_add] at t
  have t' := (mul_eq_zero.mp t).resolve_right w
  simp only [read,sum_insert (show i ∉ ({j} : Finset ℕ) by simp [ne]),sum_singleton,
    t',zero_mul,add_zero] at u
  rcases mem_insert.mp hk with rfl|hy
  · exact (mul_eq_zero.mp u).resolve_right v
  rwa [mem_singleton.mp hy]

theorem Ends.base (e : Ends R a b i) (g : Triangle R V A) (or : Ordered R V)
    (hr : i ∈ R) (ni : i ∉ V) (v : a i ≠ 0) (z : b i = 0) (k : Peak R b j) :
    Best R (Pair V A a b) {i,j} := by
  have l : j < i := lt_of_not_ge fun h => k.2.1
    (h.eq_or_lt.elim (fun h => h ▸ z) (fun h => (e _ k.1 h).2))
  have nj : j ∉ V := fun t => l.not_gt (or _ hr ni _ t)
  refine ⟨insert_subset hr (singleton_subset_iff.mpr k.1),source_pair hr ni nj v z k.2.1,?_⟩
  intro Q sub ok
  have card := e.sources g or hr ni ok sub
  by_cases t : i ∈ Q
  · obtain ⟨p,hp,np⟩ := (show Present Q b from by_contra fun h => ok.swap.nonzero (not_present.mp h))
    have u : i ≠ p := fun q => np (q ▸ z)
    have eq : ({i,p} : Finset ℕ) = Q :=
      eq_of_subset_of_card_le (insert_subset t (singleton_subset_iff.mpr hp)) (by simp [card,u])
    rw [← eq]
    intro s hs ns
    rcases mem_insert.mp hs with rfl|w
    · exact False.elim (ns (mem_insert_self _ _))
    have m := mem_singleton.mp w
    subst s
    have n : p ≠ j := fun q => ns (mem_insert_of_mem (mem_singleton.mpr q))
    exact ⟨j,by simp,by simp [l.ne,n.symm],lt_of_le_of_ne (k.le (sub hp) np) n⟩
  have low := ok.below g sub (i:=i+1) e
  exact Covers.first (mem_insert_self ..) t
    (fun s hs => lt_of_le_of_ne (Nat.le_of_lt_succ (low _ hs)) (fun y => t (y ▸ hs)))

end NR15.DP
