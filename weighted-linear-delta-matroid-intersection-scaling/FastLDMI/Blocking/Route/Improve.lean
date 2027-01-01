import FastLDMI.Blocking.Route.Exchange

/-! A return walk through an unused highest-priority position gives
a strictly better witness for the same two terminal columns. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}


theorem coeff_supp (n : Supp (P ∆ C) w)
    (k : ∀ j ∈ (P ∆ C) \ S, w ⬝ᵥ A j = 0) : Supp C (coeff A S P w) := by
  intro i hi
  by_cases e : i ∈ P
  · by_cases b : i ∈ S
    · simp [coeff,e,b]
    have m : i ∈ (P ∆ C) \ S := by simp [mem_symmDiff,e,b,hi]
    simp [coeff,e,b,k i m]
  have m : i ∉ P ∆ C := by simp [mem_symmDiff,e,hi]
  simp [coeff,e,n i m]

theorem Dual.transform (d : Dual A S P x y D)
    (h : Works A S P x y) (a : Anchor S P s q) (hw : Supp (P ∆ C) w)
    (k : ∀ j ∈ (P ∆ C) \ S, w ⬝ᵥ A j = 0)
    (l : w ⬝ᵥ x = 0) (r : w ⬝ᵥ y = 0) :
    Null (exchange A D S P s q) C (coeff A S P w) := by
  refine ⟨coeff_supp hw k,?_⟩
  intro i hi
  have e := d.decompose h l r
  by_cases p : i ∈ P
  · have z : w i = 0 := hw _ (by simp [mem_symmDiff,p,hi])
    simp only [mv,exchange_target p]
    rw [show (∑ j, D j i * coeff A S P w j) = mix D (coeff A S P w) i from
      Finset.sum_congr rfl (fun _ _ => mul_comm ..),e,z]
  by_cases m : i ∈ S
  · apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j=q
    · subst j
      obtain ⟨f,b⟩ := mem_inter.mp a.old
      simp [coeff,f,b]
    simp [exchange,p,m,hj]
  have z := k i (by simp [mem_symmDiff,p,m,hi])
  simp only [mv,exchange_via p m]
  rw [show (∑ j, (D j ⬝ᵥ A i) * coeff A S P w j) =
    ∑ j, coeff A S P w j * (D j ⬝ᵥ A i) from
    Finset.sum_congr rfl (fun _ _ => mul_comm ..),←mix_dot,e,z]

theorem Dual.toggle (d : Dual A S P x y D) (h : Works A S P x y)
    (a : Anchor S P s q) (v : Circuit (exchange A D S P s q) L t C) :
    Works A S (P ∆ C) x y := by
  refine ⟨a.balance d h v,?_⟩
  intro w n k l r i
  have z := v.reg _ (d.transform h a n k l r)
  have e := congrFun (d.decompose h l r) i
  rw [←e]
  simp [mix,z]

def before (L : Finset I) (t : I) := L.filter (· ≤ t)

omit [Fintype I] in
@[simp] theorem mem_before : i ∈ before L t ↔ i ∈ L ∧ i ≤ t := by simp [before]

theorem Best.no_return (b : Best A S L P x y) (d : Dual A S P x y D)
    (a : Anchor S P s q) (fresh : t ∉ P) {u : List I}
    (w : Walk (exchange A D S P s q) (before L t) t t u) (n : u ≠ []) : False := by
  obtain ⟨C,c⟩ := w.cycle n
  have hs : P ∆ C ⊆ L := by
    intro i hi
    rcases mem_symmDiff.mp hi with k | k
    · exact b.1 k.1
    exact (mem_before.mp (c.inside k.1)).1
  have k := b.2.2 _ hs (d.toggle b.2.1 a c)
  obtain ⟨j,hj,ej,lt⟩ := k t (by simp [mem_symmDiff,c.hit,fresh]) fresh
  exact ej (mem_symmDiff.mpr (.inl ⟨hj,fun hc =>
    (not_lt_of_ge (mem_before.mp (c.inside hc)).2) lt⟩))

end
end FastLDMI.Blocking.Route
