import FastLDMI.Stability.Root

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle Arbor
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V} {q : V → ℤ} {L M : Matrix V V K}
  {c : V → Bool} {τ : Twig V K} {x : Bed V K} {a : V → Twig V K} {l t : ℤ}
  {e : U → V} {k : U} {f : V → K}

variable {X : Store V K}

theorem degree_iff (v : Forest P C X L) (alt : Alt P.mat) (m : Closed P c) (s : Span C e)
    (p : 0 ≤ t) :
    Fits (X.q ∘ e) (2*t) (project (P.tile e X.q L) (c ∘ e)) ↔ Bound C c X t := by
  classical
  refine ⟨?_,fun b => (root v alt m s p b).1⟩
  intro f i j u
  let A := univ.filter (fun z : V × V => Sep C c z.1 z.2)
  have h : (i,j) ∈ A := mem_filter.mpr ⟨mem_univ _,u⟩
  obtain ⟨⟨k,r⟩,z,b⟩ := A.exists_max_image (fun z => joint X z.1 z.2) ⟨_,h⟩
  have w : Bound C c X (joint X k r) :=
    fun x y d => b (x,y) (mem_filter.mpr ⟨mem_univ _,d⟩)
  by_contra n
  have d : t < joint X k r := lt_of_lt_of_le (lt_of_not_ge n) (w i j u)
  have k₀ := (root v alt m s (joint_nonneg X k r) w).2 (by omega)
    ⟨k,r,(mem_filter.mp z).2,rfl⟩
  exact k₀ (f.drop (by omega))

def Cut (P : Input V K) (C : V → Prop) (i j : V) (c : V → Bool) :=
  Closed P c ∧ c i ≠ c j ∧ ∀ z, c z = true → C z

omit [Fintype V] in
theorem cut_children (inv : Function.Involutive P.mate) (v : Surface P C x M)
    (r : C i) (n : x.m i ≠ x.m j) :
    ∃ c, Cut P C i j c ∧ ∀ a b, Sep C c a b → x.m a ≠ x.m b := by
  classical
  let c := fun a => decide (C a ∧ x.m a = x.m i)
  have val (a) (s : C a) : c a = decide (x.m a = x.m i) := by simp [c,s]
  refine ⟨c,⟨?_,?_,?_⟩,?_⟩
  · intro a
    by_cases k : C a
    · rw [val _ (v.mate k),val _ k,v.same k]
    have h : ¬ C (P.mate a) := fun b => k (inv a ▸ v.mate b)
    simp [c,k,h]
  · simp [c,r,Ne.symm n]
  · intro a u; exact (of_decide_eq_true u).1
  rintro a b ⟨u,w,d⟩ e
  apply d
  rw [val _ u,val _ w,e]

omit [Fintype V] [DecidableEq V] [Field K] in
theorem inside {i₀ j₀ : V} {m : V → V} (k : Cut P (region C m h) i j c)
    (s : Sep C c i₀ j₀) (d : m i₀ = m j₀) :
    m i₀ = h ∧ Sep (region C m h) c i₀ j₀ := by
  obtain ⟨a,b,n⟩ := s
  have u : m i₀ = h := by
    by_cases f : c i₀ = true
    · exact (k.2.2 _ f).2
    have z : c j₀ = true := by cases q : c j₀ <;> simp_all
    exact d.trans (k.2.2 _ z).2
  exact ⟨u,⟨a,u⟩,⟨b,d.symm.trans u⟩,n⟩

end
end FastLDMI.Stability
