import FastLDMI.Bundle.Replace

/-!
# Replacing all children in a context

Use a relation on *sets* of realizable planes. An unchanged child can
also be a prescribed singleton, with no port assumption.
-/

open Matrix Finset
open scoped Matrix
namespace FastLDMI.Polar
variable {V I K : Type} [Field K] [Fintype V] [DecidableEq V]

def Stars (h : V) (P : Rep V K) := ∃ j, P = graph (pattern j h) 0

structure Full (h : V) (A : Rep V K → Prop) : Prop where
  plane : ∀ P, A P → Plane P
  lines : ∀ P, A P → ∃ v, Ray h v P
  tests : ∀ r : V → K, r ≠ 0 → ∃ P, A P ∧ Tests P h r

theorem full_stars (K : Type) [Field K] (h : V) : Full (K := K) h (Stars h) := by
  constructor
  · rintro _ ⟨j,rfl⟩
    apply (graph_plane _ _).mpr
    constructor <;> intros <;> simp
  · rintro _ ⟨j,rfl⟩
    exact ⟨_,Ray.unit ..⟩
  · intro r hne
    obtain ⟨j,b⟩ : ∃ j, r j ≠ 0 := by
      by_contra bad
      exact hne (funext fun j => by by_contra m; exact bad ⟨j,m⟩)
    exact ⟨_,⟨j,rfl⟩,(Ray.unit h j).tests.mpr (by rw [dotProduct_comm,Star.unit_dot]; exact b)⟩

namespace Bundle
variable [Fintype I] [DecidableEq I]
  {g : V → I} {E : Rep V K}

abbrev Choices {V I : Type} (g : V → I) (K : Type) :=
  ∀ i, Rep (Part g i) K → Prop

def Accept (A : Choices g K) (E : Rep V K) :=
  ∃ P : Family g K, (∀ i, A i (P i)) ∧ Apart (direct g P) E

variable {A B : Choices g K}

theorem replace_all (e : Plane E) (p : ∀ i R, A i R → Plane R)
    (h : ∀ i R, A i R → B i R ∨ ∃ k v, Ray k v R ∧ Full k (B i))
    (ok : Accept A E) : Accept B E := by
  obtain ⟨P,a,t⟩ := ok
  suffices ∀ s : Finset I, ∃ Q : Family g K, Apart (direct g Q) E ∧
      (∀ i, Plane (Q i)) ∧ (∀ i ∈ s, B i (Q i)) ∧ ∀ i ∉ s, Q i = P i by
    obtain ⟨Q,u,_,b,_⟩ := this univ
    exact ⟨Q,fun i => b i (mem_univ _),u⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨P,t,fun i => p i _ (a i),by simp,fun _ _ => rfl⟩
  | @insert i s d ih =>
    obtain ⟨Q,u,q,b,m⟩ := ih
    have ai : A i (Q i) := (m i d).symm ▸ a i
    obtain ⟨T,v,r,j,k⟩ : ∃ T : Family g K, Apart (direct g T) E ∧ Plane (T i) ∧
        B i (T i) ∧ ∀ z, z ≠ i → T z = Q z := by
      rcases h i _ ai with y | ⟨l,w,lw,f⟩
      · exact ⟨Q,u,q i,y,fun _ _ => rfl⟩
      obtain ⟨r,n,_,c⟩ := detect e q u lw
      obtain ⟨R,z,pass⟩ := f.tests r n
      obtain ⟨v,lv⟩ := f.lines _ z
      let T := Function.update Q i R
      have ti : T i = R := Function.update_self ..
      have tj (j) (d : j ≠ i) : T j = Q j := Function.update_of_ne d _ _
      have plane : Plane (T i) := ti.symm ▸ f.plane _ z
      refine ⟨T,?_,plane,ti.symm ▸ z,tj⟩
      exact (c T v plane (ti.symm ▸ lv) (fun j k => (tj j k).symm)).mpr (ti.symm ▸ pass)
    refine ⟨T,v,fun z => ?_,fun z hz => ?_,fun z hz => ?_⟩
    · by_cases y : z = i
      · subst z; exact r
      rw [k z y]; exact q z
    · by_cases y : z = i
      · subst z; exact j
      rw [k z y]; exact b z ((mem_insert.mp hz).resolve_left y)
    · have o := not_or.mp (mt mem_insert.mpr hz)
      exact (k z o.1).trans (m z o.2)

theorem exchange (e : Plane E)
    (f : ∀ i, (A i = B i ∧ ∀ R, A i R → Plane R) ∨ ∃ k, Full k (A i) ∧ Full k (B i)) :
    Accept A E ↔ Accept B E := by
  constructor
  · apply replace_all e
    · intro i
      rcases f i with p | ⟨_,a,_⟩
      · exact p.2
      exact a.plane
    · intro i R h
      rcases f i with ⟨d,_⟩ | ⟨k,a,b⟩
      · exact Or.inl (d ▸ h)
      obtain ⟨v,r⟩ := a.lines _ h
      exact Or.inr ⟨k,v,r,b⟩
  · apply replace_all e
    · intro i
      rcases f i with ⟨d,p⟩ | ⟨_,_,b⟩
      · rw [← d]; exact p
      exact b.plane
    · intro i R h
      rcases f i with ⟨d,_⟩ | ⟨k,a,b⟩
      · exact Or.inl (d.symm ▸ h)
      obtain ⟨v,r⟩ := b.lines _ h
      exact Or.inr ⟨k,v,r,a⟩

end Bundle
end FastLDMI.Polar
