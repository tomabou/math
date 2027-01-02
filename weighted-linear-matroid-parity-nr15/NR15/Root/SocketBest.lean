import NR15.Root.Socket

/-! The best success stays best after redirecting the higher arms.
An old rank-one failure certificate may be reused with its old output. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Relay.Lead
open DP Finset
variable {F : Type} [Field F] {P Q R V E : Finset ℕ} {A : Columns F} {a b x y : Col F}
  {i j h k : ℕ} (u : Lead R V E j A)
include u

theorem best (w : Best R (Pair V A a b) P) (pj : j ∈ P) :
    Best R (Pair V (raise E j A) a b) P := by
  have stay := u.no_touch w.sub w.ok pj
  refine ⟨w.sub,(u.untouched w.sub stay).mpr w.ok,?_⟩
  intro Q s test
  by_cases d : ∀ i ∈ Q, i ∉ E
  · exact w.top _ s ((u.untouched s d).mp test)
  push Not at d
  obtain ⟨k,qk,ke⟩ := d
  obtain ⟨m,t⟩ := u.touch test qk ke
  have base := w.top _ ((erase_subset _ _).trans s) ((u.reduce s m t).mp test)
  have high := u.order k ke
  obtain ⟨l,pl,nl,kl⟩ := base k (mem_erase.mpr ⟨high.ne',qk⟩) (fun e => stay k e ke)
  intro i qi ni
  obtain ⟨v,pv,nv,l1⟩ := base i (mem_erase.mpr ⟨fun e => ni (e ▸ pj),qi⟩) ni
  by_cases e : v = j
  · subst v
    exact ⟨l,pl,fun o => nl (mem_erase.mpr ⟨(high.trans kl).ne',o⟩),
      l1.trans (high.trans kl)⟩
  exact ⟨v,pv,fun o => nv (mem_erase.mpr ⟨e,o⟩),l1⟩

theorem pivot_unchanged (w : Best R (Pair V A a b) P) (pj : j ∈ P)
    {k} (pk : k ∈ P) : raise E j A k = A k :=
  ite_eq_right (u.no_touch w.sub w.ok pj _ pk)

theorem failure (w : ¬ ∃ P ⊆ R, Pair V A a b P) :
    ¬ ∃ Q ⊆ R, Pair V (raise E j A) a b Q := by
  rintro ⟨Q,s,test⟩
  by_cases d : ∀ i ∈ Q, i ∉ E
  · exact w ⟨_,s,(u.untouched s d).mp test⟩
  push Not at d
  obtain ⟨k,qk,ke⟩ := d
  obtain ⟨m,t⟩ := u.touch test qk ke
  exact w ⟨_,(erase_subset _ _).trans s,(u.reduce s m t).mp test⟩

theorem forward_cut (C : Cut V R A) :
    ∃ B : Cut V R (raise E j A), C.part ⊆ B.part ∧ C.out = B.out ∧
      (∀ a, C.Tag a → B.Tag a) ∧ (∀ k ∈ B.part, B.Tag (raise E j A k)) ∧
      (B.part = C.part ∨ B.part = insert j C.part) := by
  let f : Col F := fun i => if i ∈ E then 0 else C.weight i
  by_cases d : ∀ k ∈ C.part, k ∉ E
  · let B : Cut V R (raise E j A) :=
      ⟨C.part,C.out,C.weight,C.sub,C.rows,fun k hk => by
        rw [raise,ite_eq_right (d _ hk)]
        exact C.rank _ hk⟩
    exact ⟨B,Subset.refl _,rfl,fun _ t => t,fun _ t => B.member t,Or.inl rfl⟩
  push Not at d
  obtain ⟨k,hk,ke⟩ := d
  let D := insert j C.part
  have dj : C.part ⊆ D := subset_insert _ _
  let g : Col F := Function.update f j (C.weight k)
  have rank : Bound R D (raise E j A) C.out g := by
    intro i hi p hp np
    have ne : p ≠ j := fun e => np (mem_insert.mpr (Or.inl e))
    have outside : p ∉ C.part := fun e => np (dj e)
    by_cases e : i = j
    · rw [e,raise,ite_eq_right u.earlier,← u.same k ke p hp,show g j = C.weight k by simp [g]]
      exact C.rank k hk p hp outside
    have pi := (mem_insert.mp hi).resolve_left e
    by_cases inside : i ∈ E
    · simp [raise,inside,Pi.single_eq_of_ne ne,g,e,f]
    rw [raise,ite_eq_right inside,show g i = C.weight i by simp [g,e,f,inside]]
    exact C.rank i pi p hp outside
  let B : Cut V R (raise E j A) := ⟨D,C.out,g,
    insert_subset u.used C.sub,insert_subset u.pivot C.rows,rank⟩
  refine ⟨B,dj,rfl,?_,fun _ t => B.member t,Or.inr rfl⟩
  rintro _ ⟨t,w⟩
  exact ⟨t,w.enlarge dj⟩

end NR15.Root.Relay.Lead
