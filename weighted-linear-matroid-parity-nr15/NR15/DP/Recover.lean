import NR15.DP.Dead

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


variable {C : Cut V R A}

def skip (D : Finset ℕ) (x : Col F) : Col F :=
  fun k => if k ∈ D then 0 else x k

theorem Project.blind (p : Project V A a b P i x) (h : Pair V A a b P)
    (pr : P ⊆ R) (u : C.Tag a) (ni : i ∉ C.part) (hr : i ∈ R) :
    Vanish (P ∩ C.part) x := by
  obtain ⟨t,w⟩ := u
  have q := h.inside pr C.sub C.rank w (-x) (C.offset P i x)
      (Cut.transit_zero pr hr ni p) (by
        change form _ _ _ _ _ = 0
        rw [Cut.residual w pr hr ni,act,p.first,sub_self])
  intro j hj
  simpa only [Pi.neg_apply,neg_eq_zero] using q.2 j hj

theorem read_skip (e : P \ D = Q \ D) (z : Vanish (P ∩ D) x)
    (w : ∀ k ∈ P \ D, a k = b k) : read Q (skip D x) b = read P x a := by
  have l (S : Finset ℕ) (t : Col F) (c : Col F) (h : Vanish (S ∩ D) t) :
      read S t c = read (S \ D) t c := by
    rw [read_split S D,h.left,add_zero]
  rw [l _ _ _ z,l Q (skip D x) b (fun _ hi => ite_eq_left (mem_inter.mp hi).2),← e]
  exact read_congr (fun i hi => ite_eq_right (mem_sdiff.mp hi).2) (fun k hk => (w k hk).symm)

theorem Project.switch (p : Project V A a b P i x) (h : Pair V A a b P)
    (pr : P ⊆ R) (u : C.Tag a) (ni : i ∉ C.part) (hr : i ∈ R)
    (eq : P \ C.part = Q \ C.part) (v : C.Tag c)
    (e : ∀ k ∈ R, k ∉ C.part → b k = d k) :
    Project V A c d Q i (skip C.part x) := by
  have r (a : Col F) : read Q (skip C.part x) a = read P x a :=
    read_skip eq (p.blind h pr u ni hr) (fun _ _ => rfl)
  have w (k : Col F) (t : C.Tag k) : read Q (skip C.part x) k = k i := by
    rw [r]
    exact (sub_eq_zero.mp (p.kill h pr u ni hr t)).symm
  refine ⟨?_,w _ v,?_⟩
  · intro j hj
    by_cases m : j ∈ C.part
    · exact w _ (C.member m)
    have q : j ∈ P \ C.part := by rw [eq]; exact mem_sdiff.mpr ⟨(mem_inter.mp hj).1,m⟩
    exact (r _).trans (p.transit _ (mem_inter.mpr ⟨(mem_sdiff.mp q).1,(mem_inter.mp hj).2⟩))
  exact (read_skip eq (p.blind h pr u ni hr)
    (fun k hk => e _ (pr (mem_sdiff.mp hk).1) (mem_sdiff.mp hk).2)).trans
    (p.second.trans (e i hr ni))

theorem Reach.switch (r : Reach R V A a b P i) (h : Pair V A a b P)
    (pr : P ⊆ R) (u : C.Tag a) (eq : P \ C.part = Q \ C.part) (v : C.Tag c)
    (e : ∀ k ∈ R, k ∉ C.part → b k = d k) :
    Reach R V A c d Q i := by
  have outside (k) (w : Reach R V A a b P k) : k ∉ Q := by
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

theorem Best.switch (g : Open R V A) (h : Best R (Pair V A a b) P)
    (u : C.Tag a) (w : Best R (Pair V A c d) Q) (v : C.Tag c)
    (e : ∀ k ∈ R, k ∉ C.part → b k = d k) :
    P \ C.part = Q \ C.part ∧ living R V A a b P = living R V A c d Q := by
  have pc : Present R c := by_contra fun z =>
    w.ok.nonzero (fun _ hi => not_present.mp z _ (w.sub hi))
  obtain ⟨D,t⟩ := chain_ex g.dag C.rows C.sub c
  have eq := (u.mend g.dag g.live h v pc (fun _ hi ni => (e _ hi ni).symm) t).unique w
  have ex : P \ C.part = Q \ C.part := by
    rw [← eq]
    have k := (t.best g.dag C.rows C.sub g.live C.rank v.choose_spec pc).sub
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun a => ⟨.inl a,a.2⟩,fun a => a.1.resolve_right (fun t => a.2 (k t))⟩
  refine ⟨ex,?_⟩
  ext i
  rw [mem_living,mem_living]
  exact ⟨fun r => r.switch h.ok h.sub u ex v e,
    fun r => r.switch w.ok w.sub v ex.symm u fun _ hi ni => (e _ hi ni).symm⟩


end NR15.DP
