import FastLDMI.Blocking.Route.Works

/-! Separation of actual sources and the solving property of a success. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}


theorem Works.selected (h : Works A S P x y)
    (hs : s ∈ P ∩ S) (ht : t ∈ P ∩ S) (e : ρ s ≠ ρ t) :
    Selected A S P x y ρ := by
  intro u g hx hy
  have k (i) (hi : i ∈ P ∩ S) : u.f + u.e*ρ i = 0 := by
    rw [← eval_src (A:=A) (mem_inter.mp hi).2]
    exact g.2 _ (mem_inter.mp hi).1
  obtain ⟨a,b⟩ := separate e (k _ hs) (k _ ht)
  rw [eval_offer] at hx hy
  have c := h.2 u.r g.1 (fun i hi => by
    obtain ⟨r,v⟩ := mem_sdiff.mp hi
    rw [←eval_via (A:=A) (ρ:=ρ) v]
    exact g.2 _ r) hx hy
  exact Col.ext a b (funext c)

theorem Works.choice (h : Works A S P x y) :
    ∃ ρ, Selected A S P x y ρ := by
  obtain ⟨s,t,k,n⟩ := Finset.card_eq_two.mp h.1
  refine ⟨LDMI.basis s, h.selected (s:=s) (t:=t) (by simp [n]) (by simp [n]) ?_⟩
  simp [LDMI.basis,k.symm]

theorem works_iff (o : Tri A) :
    Works A S P x y ↔ ∃ ρ, Selected A S P x y ρ :=
  ⟨Works.choice,by rintro ⟨_,h⟩;exact h.works o⟩

theorem Works.solve (o : Tri A) (h : Works A S P x y)
    (g : I → K) (a b : K) :
    ∃ w, Supp P w ∧ (∀ i ∈ P \ S, w ⬝ᵥ A i = g i) ∧ w ⬝ᵥ x = a ∧ w ⬝ᵥ y = b := by
  obtain ⟨ρ,u⟩ := h.choice
  obtain ⟨v,hv,k,r,d⟩ := Two.solve (o.tagged S ρ) u g a b
  rw [eval_offer] at r d
  refine ⟨v.r,hv,?_,r,d⟩
  intro i hi
  obtain ⟨l,n⟩ := mem_sdiff.mp hi
  rw [←eval_via (A:=A) (ρ:=ρ) n]
  exact k _ l

theorem Works.unique (h : Works A S P x y) {u v : I → K}
    (same : ∀ i, i ∉ P → u i = v i)
    (via : ∀ i ∈ P \ S, u ⬝ᵥ A i = v ⬝ᵥ A i)
    (first : u ⬝ᵥ x = v ⬝ᵥ x) (second : u ⬝ᵥ y = v ⬝ᵥ y) :
    u = v := by
  have hz := h.2 (u-v)
    (fun i hi => sub_eq_zero.mpr (same i hi))
    (fun i hi => by rw [sub_dotProduct, via i hi, sub_self])
    (by rw [sub_dotProduct, first, sub_self]) (by rw [sub_dotProduct, second, sub_self])
  exact funext fun i => sub_eq_zero.mp (hz i)

theorem Works.kill (h : Works A S P x y) (n : i ∈ P) :
    (∃ j ∈ P \ S, A j i ≠ 0) ∨ x i ≠ 0 ∨ y i ≠ 0 := by
  by_contra! e
  have z := h.2 (LDMI.basis i)
    (fun k hk => if_neg (by intro l; exact hk (l.symm ▸ n)))
    (fun j hj => by simpa [dotProduct,LDMI.basis] using e.1 j hj)
    (by simpa [dotProduct,LDMI.basis] using e.2.1)
    (by simpa [dotProduct,LDMI.basis] using e.2.2)
  simpa [LDMI.basis] using z i

end
end FastLDMI.Blocking.Route
