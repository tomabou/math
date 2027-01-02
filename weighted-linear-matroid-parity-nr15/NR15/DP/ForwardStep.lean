import NR15.DP.Projection

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

variable {k : ℕ}

theorem Ends.zero (e : Ends R a b i) (g : Triangle R V A) (sub : P ⊆ R)
    (h : Pair V A a b P) (hr : k ∈ R) (l : i < k)
    (p : Project V A a b P k x) : Vanish P x := by
  have u := h.below g sub (i:=i+1) e
  apply p.zeros h _ (e _ hr l).1 (e _ hr l).2
  intro j hj
  exact g _ (mem_inter.mp hj).2 _ hr
    ((Nat.le_of_lt_succ (u j (mem_inter.mp hj).1)).trans l.le)

theorem Project.pivot (p : Project V A a b (insert i P) k x)
    (g : Triangle R V A) (hr : i ∈ R) (hi : i ∈ V) (z : b i = 0)
    (l : Early P i) : Project V A (A i) b P k x := by
  have w (j) (hj : j ∈ insert i P) (vj : j ∈ V) :
      read P x (A j) = A j k := by
    have e := p.transit _ (mem_inter.mpr ⟨hj,vj⟩)
    have ji : j ≤ i := by
      rcases mem_insert.mp hj with rfl|v
      · exact le_rfl
      exact (l j v).le
    rwa [read_insert l.notMem,g j vj i hr ji,mul_zero,zero_add] at e
  refine ⟨fun j hj => w _ (mem_insert_of_mem (mem_inter.mp hj).1) (mem_inter.mp hj).2,
    w i (mem_insert_self ..) hi,?_⟩
  have e := p.second
  rwa [read_insert l.notMem,z,mul_zero,zero_add] at e

theorem Reach.pivot (u : Reach R V A a b (insert i P) k) (e : Ends R a b i)
    (g : Triangle R V A) (hr : i ∈ R) (hi : i ∈ V) (z : b i = 0) (l : Early P i)
    (h : Best R (Pair V A a b) (insert i P)) (lt : k < i) :
    Reach R V A (A i) b P k := by
  induction u with
  | source hv np ns => exact .source hv (fun v => np (mem_insert_of_mem v)) ns
  | @next j r x hj hv np ns p w ih =>
    have ne : j ≠ i := fun t => hj.row.2 (mem_insert.mpr (.inl t))
    have ji : j < i := by
      apply lt_of_not_ge
      intro u
      have q := e.zero g h.sub h.ok hj.row.1 (lt_of_le_of_ne u ne.symm) p
      apply w
      rw [act,g r ns _ hj.row.1 (lt.le.trans u),q.left,sub_self]
    refine .next (ih ji) hv (fun v => np (mem_insert_of_mem v)) ns (p.pivot g hr hi z l) ?_
    rwa [act,read_insert l.notMem,g _ ns _ hr lt.le,mul_zero,zero_add] at w

theorem Ends.forward_insert (e : Ends R a b i) (g : Triangle R V A) (hi : i ∈ V)
    (hr : i ∈ R) (v : a i ≠ 0) (z : b i = 0) (h : Best R (Pair V A (A i) b) P)
    (u : Forward R V A (A i) b P) : Forward R V A a b (insert i P) := by
  have q := e.best g hi hr v z h
  have l := h.ok.below g h.sub (e.lower g hi z)
  intro k hk x p j hj w
  rcases lt_trichotomy k i with lt|eq|gt
  · have jp := (mem_insert.mp hj).resolve_left (fun r => (lt_of_le_of_lt w lt).ne r)
    exact u _ (hk.pivot e g hr hi z l q lt) _ (p.pivot g hr hi z l) j jp w
  · exact False.elim (hk.row.2 (mem_insert.mpr (.inl eq)))
  exact e.zero g q.sub q.ok hk.row.1 gt p _ hj

theorem Ends.forward_base (e : Ends R a b i) (hr : i ∈ R)
    (v : a i ≠ 0) (z : b i = 0) (t : Peak R b j) :
    Forward R V A a b {i,j} := by
  have ne : i ≠ j := fun u => t.2.1 (u ▸ z)
  intro k hk x p r rP le
  have n : i ≠ k := fun u => hk.row.2 (mem_insert.mpr (.inl u.symm))
  have m : j ≠ k := fun u => hk.row.2 (mem_insert_of_mem (mem_singleton.mpr u.symm))
  have l : j < i := lt_of_not_ge fun u => t.2.1
    (u.eq_or_lt.elim (fun a => a ▸ z) (fun a => (e _ t.1 a).2))
  have lt : j < k := by
    apply lt_of_le_of_ne _ m
    refine le_trans ?_ le
    rcases mem_insert.mp rP with rfl|w
    · exact l.le
    exact le_of_eq (mem_singleton.mp w).symm
  have b0 := p.second
  have ni : i ∉ ({j} : Finset ℕ) := by simp [ne]
  rw [read_insert ni,z,mul_zero,zero_add,t.2.2 _ hk.row.1 lt] at b0
  have xj : x j = 0 := (mul_eq_zero.mp (by
    simpa only [read,sum_singleton] using b0 : x j * b j = 0)).resolve_right t.2.1
  rcases mem_insert.mp rP with rfl|w
  · have a0 := p.first
    rw [read_insert ni,(e _ hk.row.1 (lt_of_le_of_ne le n)).1] at a0
    simp only [read,sum_singleton,xj,zero_mul,add_zero] at a0
    exact (mul_eq_zero.mp a0).resolve_right v
  rwa [mem_singleton.mp w]

end NR15.DP
