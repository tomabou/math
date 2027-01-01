import FastLDMI.Blocking.Pipe.Bond

/-! Every split precomputed from rank two on a later block survives
in any failure certificate, even when the replay bypasses that split. -/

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

omit [Fintype I]

theorem Dye.force (h : Guide A S L) (d : Dye A S L U p)
    (m : Tip S L x y i) (b : Signal L y)
    (r : Along (L \ U) p x) (s : Along (L \ U) p y) :
    i ∈ U := by
  by_contra v
  have q := mem_sdiff.mpr ⟨m.last.1,v⟩
  obtain ⟨c,f⟩ := r
  have t : p i ≠ 0 := fun n => m.active (by rw [f i q,n,mul_zero])
  obtain ⟨a,e⟩ := s
  have a₀ := (mul_eq_zero.mp ((e i q).symm.trans m.quiet)).resolve_right t
  obtain ⟨j,l,g⟩ := b
  have k : j ∈ U := by_contra fun n => g (by
    rw [e j (mem_sdiff.mpr ⟨l,n⟩),a₀,zero_mul])
  let u := U.min' ⟨j,k⟩
  have y₀ : u ∈ U := min'_mem _ _
  have z : u < i := lt_of_le_of_lt (min'_le _ _ k) (m.lower l g)
  obtain ⟨n,w,b⟩ := h.field _ (d.sub y₀)
  have o : n ∉ U := fun e => b (h.upper _ _ (min'_le _ _ e))
  obtain ⟨j,r⟩ := d.one _ y₀
  have zero := (mul_eq_zero.mp ((r _ q).symm.trans (h.upper _ _ z.le))).resolve_right t
  exact b (by rw [r n (mem_sdiff.mpr ⟨w,o⟩),zero,zero_mul])

omit [LinearOrder I] in
theorem Along.sub_mul {m : K} (r : Along L p x) (q : Along L p y) :
    Along L p (y - m • x) := by
  obtain ⟨a,f⟩ := r
  obtain ⟨b,g⟩ := q
  exact ⟨b - m*a,fun i l => by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,f i l,g i l,_root_.sub_mul,mul_assoc]⟩

def later (x y : I → K) (i : I) := y - (y i / x i) • x

theorem last_later (a : i ∈ L \ S) (v : x i ≠ 0)
    (l : Last L (offer x) (offer y) i) :
    Tip S L x (later x y i) i := by
  refine ⟨a,⟨l.1,.inl v,?_⟩,v,?_⟩
  · intro j k e
    apply l.2.2 _ k
    rcases e with f|f
    · exact Or.inl f
    have u : x j ≠ 0 ∨ y j ≠ 0 := by
      by_contra! g
      exact f (show later x y i j = 0 by simp [later,g])
    exact u
  simp [later,div_mul_cancel₀ _ v]

theorem split_forced (h : Guide A S L)
    (a : Dye A S L U p) (r : Along (L \ U) p x) (s : Along (L \ U) p y)
    (m : i ∈ L \ S) (v : x i ≠ 0) (l : Last L (offer x) (offer y) i)
    (e : Signal L (later x y i)) :
    i ∈ U ∧ Along (L \ U) p (A i) ∧ Along (L \ U) p (later x y i) := by
  have c : Along (L \ U) p (later x y i) := r.sub_mul s
  have q := a.force h (last_later m v l) e r c
  exact ⟨q,a.one _ q,c⟩

end
end FastLDMI.Blocking.Route.Pipe
