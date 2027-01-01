import FastLDMI.Blocking.Pipe.Prize

/-! Elementary operations on the two endpoints. -/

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


theorem move_swap (a : Works A S P x y) : Works A S P y x :=
  ⟨a.1,fun w h p m n => a.2 w h p n m⟩

theorem Closed.swap (a : Closed A S L x y) : Closed A S L y x :=
  fun _ l w => a _ l (move_swap w)

theorem Prize.swap (a : Prize A S L x y P R) : Prize A S L y x P R :=
  ⟨⟨a.best.1,move_swap a.best.2.1,
    fun _ m n => a.best.2.2 _ m (move_swap n)⟩,
   fun D d => a.dead D ⟨d.off,d.via,d.right,d.left⟩⟩

variable {a₀ : K}

theorem replace_second (e : ∀ w : I → K, w ⬝ᵥ x = 0 → w ⬝ᵥ y = w ⬝ᵥ z)
    (q : Works A S P x y) : Works A S P x z :=
  ⟨q.1,fun w h v k p => q.2 w h v k ((e w k).trans p)⟩

theorem Prize.rotate (a : Prize A S L x y P R)
    (e : ∀ w : I → K, w ⬝ᵥ x = 0 → w ⬝ᵥ y = w ⬝ᵥ z) :
    Prize A S L x z P R := by
  refine ⟨⟨a.best.1,replace_second e a.best.2.1,
    fun _ m n => a.best.2.2 _ m (replace_second (fun _ h => (e _ h).symm) n)⟩,?_⟩
  intro D d
  exact a.dead D ⟨d.off,d.via,d.left,fun i => (e _ (d.left i)).trans (d.right i)⟩

theorem Prize.diff (a : Prize A S L x (y - a₀ • x) P R) :
    Prize A S L x y P R :=
  a.rotate (fun _ h => by rw [dotProduct_sub,dotProduct_smul,h,smul_zero,sub_zero])

omit [Fintype I] [LinearOrder I] in
theorem Along.mix (a : Along L p x) (b : Along L p (y - a₀ • x)) :
    Along L p y := by
  obtain ⟨c,t⟩ := a
  obtain ⟨d,k⟩ := b
  refine ⟨d + a₀ * c,fun i m => ?_⟩
  have z := k i m
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,t i m] at z
  rw [add_mul,mul_assoc,←z]
  abel

theorem Prize.signal (o : Tri A) (q : Prize A S L x y P R) : Signal L x := by
  obtain ⟨w,h,_,r,_⟩ := q.best.2.1.solve o 0 1 0
  by_contra! u
  have b : ∀ i ∈ L, x i = 0 := fun _ k => by_contra fun n => u ⟨_,k,n⟩
  have g : w ⬝ᵥ x = w ⬝ᵥ 0 := Arms.support_dot (h.mono q.best.1) b
  exact one_ne_zero (r.symm.trans (g.trans (dotProduct_zero w)))

theorem Closed.dark (o : Tri A) (q : ¬Signal L x) : Closed A S L x y := by
  intro P l w
  obtain ⟨z,h,_,r,_⟩ := w.solve o 0 1 0
  have b : ∀ i ∈ L, x i = 0 := fun _ k => by_contra fun n => q ⟨_,k,n⟩
  have g : z ⬝ᵥ x = z ⬝ᵥ 0 := Arms.support_dot (h.mono l) b
  exact one_ne_zero (r.symm.trans (g.trans (dotProduct_zero z)))

end
end FastLDMI.Blocking.Route.Pipe
