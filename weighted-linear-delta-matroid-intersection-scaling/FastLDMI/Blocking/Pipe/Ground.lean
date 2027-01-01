import FastLDMI.Blocking.Pipe.Preserved

/-! Base of the pipeline. With source rows only, two scans recover
the preferred supporting pair or a rank-one certificate. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}


theorem only_pair (m : i ≠ j) (s : Supp ({i,j} : Finset I) x) :
    x ⬝ᵥ y = x i * y i + x j * y j := by
  have v := sum_subset (subset_univ ({i,j} : Finset I)) (f:=fun t => x t * y t)
    (fun t _ e => by simp [s _ e])
  exact v.symm.trans (sum_pair m)

theorem pair_works (u : i ∈ S) (v : j ∈ S) (m : i ≠ j)
    (a : x i ≠ 0) (b : y i = 0) (c : y j ≠ 0) :
    Works A S {i,j} x y := by
  have r : ({i,j} : Finset I) ⊆ S := insert_subset u (singleton_subset_iff.mpr v)
  refine ⟨by rw [inter_eq_left.mpr r];simp [m],?_⟩
  intro w p _ f g l
  rw [only_pair m p,b,mul_zero,zero_add] at g
  have t := (mul_eq_zero.mp g).resolve_right c
  rw [only_pair m p,t,zero_mul,add_zero] at f
  have y := (mul_eq_zero.mp f).resolve_right a
  by_cases z : l ∈ ({i,j} : Finset I)
  · rcases mem_insert.mp z with rfl|j
    · exact y
    rw [mem_singleton.mp j];exact t
  exact p _ z

theorem pair_best (o : Tri A)
    (l : Last S (offer x) (offer y) i)
    (a : x i ≠ 0) (b : y i = 0) (c : High S (offer y) j) :
    Best A S S {i,j} x y := by
  have t : i ≠ j := fun e => c.2.1 (e ▸ b)
  refine ⟨insert_subset l.1 (singleton_subset_iff.mpr c.1),
    pair_works l.1 c.1 t a b c.2.1,?_⟩
  intro P p w
  by_cases u : i ∈ P
  · have k := w.1
    rw [inter_eq_left.mpr p] at k
    obtain ⟨m,n,d,rfl⟩ := card_eq_two.mp k
    have f : ∃ q ∈ ({m,n} : Finset I), y q ≠ 0 := by
      obtain ⟨z,e,_,_,g⟩ := w.solve o 0 0 1
      by_contra! r
      have h : z ⬝ᵥ y = z ⬝ᵥ 0 := Arms.support_dot e (fun i k => r i k)
      exact one_ne_zero (g.symm.trans (h.trans (dotProduct_zero z)))
    obtain ⟨q,g,h⟩ := f
    have e : q ≠ i := fun e => h (e.symm ▸ b)
    have g₀ := p g
    have z : ({m,n} : Finset I) = {i,q} :=
      eq_of_subset_of_card_le (insert_subset u (singleton_subset_iff.mpr g))
        (by simp [d,e.symm]) |>.symm
    rw [z]
    apply Beats.add _ (by simpa using t)
    intro v n p
    rw [mem_singleton.mp n] at p ⊢
    exact ⟨j,mem_singleton_self _,fun x => p
      (mem_singleton.mpr (mem_singleton.mp x).symm),
      lt_of_le_of_ne (c.2.2 _ (g₀) h) (fun x => p (mem_singleton.mpr x))⟩
  apply Beats.latest
  intro k m
  rcases w.kill m with ⟨j,n,_⟩|e
  · exact ((mem_sdiff.mp n).2 (p (mem_sdiff.mp n).1)).elim
  exact lt_of_le_of_ne (l.2.2 _ (p m) e) (fun z => u (z ▸ m))

end
end FastLDMI.Blocking.Route.Pipe
