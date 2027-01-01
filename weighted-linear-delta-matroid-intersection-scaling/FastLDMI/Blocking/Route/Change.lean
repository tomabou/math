import FastLDMI.Blocking.Route.Switch

/-! Invariance under replacing one candidate by a nonzero multiple
plus higher-priority copies. The premise is expressed by scalar
tests, so no coordinates of a spanning relation are needed. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}


structure Change (A B : I → I → K) (S L : Finset I) (x y : I → K) (i : I) : Prop where
  other : ∀ j, j ≠ i → A j = B j
  test : ∀ u, Supp L u →
    (∀ j, Higher A S L x y i j → u ⬝ᵥ A j = 0) →
    (u ⬝ᵥ A i = 0 ↔ u ⬝ᵥ B i = 0)

theorem Change.same (e : Change A B S L x y i)
    (m : j ∈ L) (n : k ∈ L) (r : Same A x y j k) :
    Same B x y j k := by
  refine ⟨r.1,r.2.1,?_⟩
  intro a
  by_cases q : a=i
  · subst a
    have hz (b) : difference K j k ⬝ᵥ A b = 0 := by rw [diff_dot,r.2.2 b,sub_self]
    have t := (e.test _ (diff_supp m n) (fun b _ => hz b)).mp (hz i)
    rwa [diff_dot,sub_eq_zero] at t
  rw [←e.other a q,r.2.2]

theorem Change.avoid (e : Change A B S L x y i) (h : i ∉ Q) :
    Works A S Q x y ↔ Works B S Q x y := by
  have g : ∀ j ∈ Q \ S, A j=B j := fun j v =>
    e.other j (fun q => h (q ▸ (mem_sdiff.mp v).1))
  exact ⟨fun v => ⟨v.1,fun w n z => v.2 w n (fun j p => by rw [g _ p];exact z j p)⟩,
    fun v => ⟨v.1,fun w n z => v.2 w n (fun j p => by rw [←g _ p];exact z j p)⟩⟩

theorem Best.keep (b : Best A S L P x y) (e : Change A B S L x y i) :
    Works B S P x y := by
  by_contra r
  obtain ⟨m,u,v,t,d⟩ := except_of_failure b.2.1 r e.other
  have h : ¬ ∀ j, Higher A S L x y i j → u ⬝ᵥ A j = 0 :=
    fun k => d ((e.test _ (v.supp.mono b.1) k).mpr t)
  push Not at h
  obtain ⟨j,w,z⟩ := h
  have p := (mem_sdiff.mp m).1
  have n := (mem_sdiff.mp w.1).2
  have y' := v.swap b.2.1 m w.2.2 n w.2.1.ne z
  have s : swapIn P i j ⊆ L :=
    insert_subset (mem_sdiff.mp w.1).1 (erase_subset _ _ |>.trans b.1)
  have nj : j ∉ P := fun c => w.2.1.ne (b.2.1.unique_row p c w.2.2)
  obtain ⟨k,q,g,l⟩ := b.2.2 _ s y' j (mem_insert_self ..) nj
  exact g (mem_insert_of_mem (mem_erase.mpr ⟨(w.2.1.trans l).ne',q⟩))

theorem Best.change (b : Best A S L P x y) (e : Change A B S L x y i) :
    Best B S L P x y := by
  refine ⟨b.1,b.keep e,?_⟩
  intro Q sub z
  by_cases r : Works A S Q x y
  · exact b.2.2 _ sub r
  obtain ⟨m,u,v,t,d⟩ := except_of_failure z r (fun j h => (e.other j h).symm)
  have h : ¬ ∀ j, Higher A S L x y i j → u ⬝ᵥ A j = 0 :=
    fun k => d ((e.test _ (v.supp.mono sub) k).mp t)
  push Not at h
  obtain ⟨j,w,y'⟩ := h
  have p := (mem_sdiff.mp m).1
  obtain ⟨l,n⟩ := mem_sdiff.mp w.1
  have dup := e.same (sub p) l w.2.2
  have y'' := v.swap z m dup n w.2.1.ne (by rwa [←e.other j w.2.1.ne'])
  have s : swapIn Q i j ⊆ L := insert_subset l (erase_subset _ _ |>.trans sub)
  have nj : j ∉ Q := fun c => w.2.1.ne (z.unique_row p c dup)
  have ni : i ∉ swapIn Q i j := by simp [swapIn,w.2.1.ne]
  exact via_swap p nj w.2.1 (b.2.2 _ s ((e.avoid ni).mpr y''))

end
end FastLDMI.Blocking.Route
