import NR15.DP.Wake

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


variable {s₀ : ℕ → ℕ} {k : ℕ} {C : Cut V R A}

theorem Wake.switch (r : Wake s₀ R V A a b P i) (h : Pair V A a b P)
    (pr : P ⊆ R) (u : C.Tag a) (eq : P \ C.part = Q \ C.part) (v : C.Tag c)
    (e : ∀ k ∈ R, k ∉ C.part → b k = d k) :
    Wake s₀ R V A c d Q i := by
  have outside (k) (w : Wake s₀ R V A a b P k) : k ∉ Q := by
    intro t
    have z : k ∈ P \ C.part := by rw [eq]; exact mem_sdiff.mpr ⟨t,w.outside h pr u⟩
    exact w.row.2 (mem_sdiff.mp z).1
  induction r with
  | source hi ni hv => exact .source hi (outside _ (.source hi ni hv)) hv
  | @next i j x ri hj nj vj p ne ih =>
    have ni := ri.outside h pr u
    refine .next ih hj (outside _ (.next ri hj nj vj p ne)) vj
      (p.switch h pr u ni ri.row.1 eq v e) ?_
    rwa [act,read_skip (a:=A j) eq (p.blind h pr u ni ri.row.1) (fun _ _ => rfl)]
  | @copy i j x ri hj nj vj p k kp kv lt id q nz ih =>
    have ni := ri.outside h pr u
    have nk : k ∉ C.part := fun t => nz (p.blind h pr u ni ri.row.1 k (mem_inter.mpr ⟨kp,t⟩))
    have qk : k ∈ Q \ C.part := eq ▸ (mem_sdiff.mpr ⟨kp,nk⟩ : k ∈ P \ C.part)
    refine .copy ih hj (outside _ (.copy ri hj nj vj p kp kv lt id q nz)) vj
      (p.switch h pr u ni ri.row.1 eq v e) (mem_sdiff.mp qk).1 kv lt id q ?_
    rwa [skip,ite_eq_right nk]

theorem Wake.pivot (u : Wake s₀ R V A a b (insert i P) k) (e : Ends R a b i)
    (g : Triangle R V A) (hr : i ∈ R) (hi : i ∈ V) (z : b i = 0) (l : Early P i)
    (h : Best R (Pair V A a b) (insert i P)) (lt : k < i) :
    Wake s₀ R V A (A i) b P k := by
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
  | @copy j r x hj hv np ns p k kp kv v id eq nz ih =>
    have ne : j ≠ i := fun t => hj.row.2 (mem_insert.mpr (.inl t))
    have ji : j < i := lt_of_not_ge fun u =>
      nz (e.zero g h.sub h.ok hj.row.1 (lt_of_le_of_ne u ne.symm) p k kp)
    exact .copy (ih ji) hv (fun v => np (mem_insert_of_mem v)) ns (p.pivot g hr hi z l)
      ((mem_insert.mp kp).resolve_left (v.trans lt).ne) kv v id eq nz

theorem Wake.to_leader {r : ℕ → ℕ} (m : Coarsens V s₀ r) (c : Classes R V A r) (g : Open R V A)
    (w : Best R (Pair V A a b) P) (v : Wake s₀ R V A a b P i) (t : i ∈ V)
    (e : r i ∉ (P ∩ V).image r) : Wake s₀ R V A a b P (r i) := by
  have h (u) (hu : Wake s₀ R V A a b P u) (q : u ∈ V) (z : r u = r i) :
      Wake s₀ R V A a b P (r i) := by
    induction hu with
    | source _ _ hv => exact False.elim (hv q)
    | copy _ _ _ _ _ kp kv _ id _ _ _ =>
      exact False.elim (e (mem_image.mpr ⟨_,mem_inter.mpr ⟨kp,kv⟩,(m _ kv _ q id).trans z⟩))
    | @next j k d h₀ hk np hv y m ih =>
      by_cases b : j ∈ cell V r k
      · exact ih (mem_cell.mp b).1 ((mem_cell.mp b).2.trans z)
      have p (l) (hl : l ∈ P) : l ∉ cell V r k := by
        intro a
        obtain ⟨v,u⟩ := mem_cell.mp a
        exact e (mem_image.mpr ⟨_,mem_inter.mpr ⟨hl,v⟩,u.trans z⟩)
      obtain ⟨f,l⟩ := c.value _ hv
      have vv : r i ∈ V := by rw [← z];exact c.mem k hv
      have pr : r i ∉ P := fun h => e (mem_image.mpr
        ⟨_,mem_inter.mpr ⟨h,vv⟩,c.fixed _ t⟩)
      refine .next h₀ (g.sub vv) pr vv y fun r₀ => m ?_
      have eq : read P d (A k) = f * read P d (A (r k)) := by
        rw [DP.read,DP.read,mul_sum]
        apply sum_congr rfl
        intro a ha
        rw [l _ (w.sub ha) (p a ha),mul_left_comm]
      unfold DP.act at r₀
      rw [DP.act,eq,l _ h₀.row.1 b,← mul_sub,z,r₀,mul_zero]
  exact h i v t rfl


end NR15.DP
