import FastLDMI.Blocking.Route.Walk

namespace FastLDMI.Blocking.Route
open LDMI Finset
variable {I K : Type} [DecidableEq I] [Field K] {A : I → I → K}
  {D : Finset I} {a b t : I} {l q : List I}

structure Circuit (A : I → I → K) (D : Finset I) (t : I) (C : Finset I)
    [Fintype I] : Prop where
  inside : C ⊆ D
  hit : t ∈ C
  reg : Reg A C
  out : ∀ i ∈ C, ∃ j ∈ C, A i j ≠ 0

namespace Walk

variable [Fintype I]

theorem Direct.kill (d : Direct A a l) {v : I → K}
    (hv : Supp l.toFinset v) (eq : ∀ i ∈ a::l, mv A v i = 0) :
    ∀ i, v i = 0 := by
  induction d with
  | nil => exact fun i => hv i (by simp)
  | @step a b l e off _ ih =>
    have h := eq a (by simp)
    rw [mv_sum _ hv,Finset.sum_eq_single b] at h
    · have hb := (mul_eq_zero.mp h).resolve_left e
      apply ih
      · intro i hi
        by_cases g : i=b
        · exact g.symm ▸ hb
        exact hv i (by simpa [g] using hi)
      exact fun i m => eq i (List.mem_cons_of_mem _ m)
    · intro i m f
      have mi : i ∈ l := by simpa [f] using m
      rw [off i mi,zero_mul]
    simp

theorem regular (w : Walk A D t t l) (n : l ≠ []) (d : Direct A t l) :
    Circuit A D t l.toFinset := by
  cases l with
  | nil => contradiction
  | cons b l =>
    have m := w.endpoint
    refine ⟨w.inside,List.mem_toFinset.mpr m,?_,?_⟩
    · rintro v ⟨hv,e⟩
      apply d.kill hv
      intro i hi
      rcases List.mem_cons.mp hi with rfl|k
      · exact e _ (List.mem_toFinset.mpr m)
      exact e _ (List.mem_toFinset.mpr k)
    intro i hi
    by_cases he : i=t
    · subst i
      cases w with
      | add _ k _ => exact ⟨_,List.mem_toFinset.mpr (List.mem_cons_self ..),k⟩
    obtain ⟨j,hj,r⟩ := w.move (List.mem_cons_of_mem _ (List.mem_toFinset.mp hi)) he
    exact ⟨j,List.mem_toFinset.mpr hj,r⟩

theorem cycle (w : Walk A D t t l) (n : l ≠ []) :
    ∃ C, Circuit A D t C := by
  classical
  let p (k : ℕ) := ∃ l, Walk A D t t l ∧ l ≠ [] ∧ l.length=k
  have e : ∃ k, p k := ⟨_, l,w,n,rfl⟩
  obtain ⟨q,r,h,g⟩ := Nat.find_spec e
  exact ⟨_,r.regular h (r.direct (fun u y z => by
    rw [g]; exact Nat.find_min' e ⟨u,y,z,rfl⟩))⟩

end Walk

theorem Circuit.incoming [Fintype I] {C : Finset I} (h : Circuit A D t C)
    (ha : a ∈ C) : ∃ b ∈ C, A b a ≠ 0 := by
  by_contra! e
  have v : Null A C (basis a) := by
    constructor
    · exact fun i hi => if_neg (by intro p;exact hi (p.symm ▸ ha))
    intro i hi
    rw [mv_basis,e _ hi]
  simpa [basis] using h.reg _ v a

end FastLDMI.Blocking.Route
