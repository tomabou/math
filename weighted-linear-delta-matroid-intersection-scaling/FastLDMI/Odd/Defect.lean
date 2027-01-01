import FastLDMI.Odd.Select

/-!
# At most two axes survive a common-prefix elimination

Three missing pivots would give three independently distinguished
null vectors. A single linear form can eliminate at most one. The
remaining two would contradict the given bordered line.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}

theorem only_one (L : BorderedLine A J f) (e : Border A J f z 0) (g : Border A J f w 0)
    (t : z i ≠ 0) (h : w i = 0) (l : w j ≠ 0) : False := by
  obtain ⟨u,_,_,_,y⟩ := L
  obtain ⟨c,rfl,_⟩ := y _ _ e
  obtain ⟨r,rfl,_⟩ := y _ _ g
  simp only [Pi.smul_apply,smul_eq_mul,mul_eq_zero] at t h l
  exact h.elim (fun e => l (by rw [e,zero_mul])) (fun e => t (by rw [e,mul_zero]))

theorem balanced (f : Fin d → K) (e : Null A J z) (g : Null A J w) :
    Border A J f ((f ⬝ᵥ z) • w - (f ⬝ᵥ w) • z) 0 := by
  constructor
  · intro i t
    simp [e.1 i t,g.1 i t]
  · intro i t
    change (A *ᵥ _) i + _ = _
    rw [mulVec_sub,mulVec_smul,mulVec_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
    have a : (A *ᵥ z) i = 0 := e.2 _ t
    have b : (A *ᵥ w) i = 0 := g.2 _ t
    simp [a,b]
  · rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_comm,
      sub_self]

theorem orthogonal (e : Null A J z) (h : f ⬝ᵥ z = 0) : Border A J f z 0 :=
  ⟨e.1,fun i hi => by rw [zero_mul,add_zero]; exact e.2 i hi,h⟩

theorem no_moment (L : BorderedLine A J f)
    (e : Null A J z) (g : Null A J w) (h : Null A J t)
    (a : z i = 0) (b : z j = 0) (c : w i = 1) (p : t i = 0) (q : t j = 1) :
    f ⬝ᵥ z = 0 := by
  by_contra n
  exact only_one L (balanced f e g) (balanced f e h)
    (i:=i) (j:=j) (by simp [a,c,n]) (by simp [a,p]) (by simp [b,q,n])

theorem defect (a : Alt A) (b : RowBasis (clip A J) D) (L : BorderedLine A J f) :
    (J \ mask D).card ≤ 2 := by
  by_contra! q
  obtain ⟨i,j,k,u,v,w,ij,ik,jk⟩ := two_lt_card_iff.mp q
  obtain ⟨x,X,h⟩ := residual_axis a b u
  obtain ⟨y,Y,g⟩ := residual_axis a b v
  obtain ⟨z,Z,l⟩ := residual_axis a b w
  have xi : x i = 1 := by simp [h i u]
  have xj : x j = 0 := by simp [h j v,ij]
  have xk : x k = 0 := by simp [h k w,ik]
  have yi : y i = 0 := by simp [g i u,Ne.symm ij]
  have yj : y j = 1 := by simp [g j v]
  have yk : y k = 0 := by simp [g k w,jk]
  have zi : z i = 0 := by simp [l i u,Ne.symm ik]
  have zj : z j = 0 := by simp [l j v,Ne.symm jk]
  have zk : z k = 1 := by simp [l k w]
  have ax := no_moment L X Y Z xj xk yj zj zk
  have ay := no_moment L Y X Z yi yk xi zi zk
  exact only_one L (orthogonal X ax) (orthogonal Y ay) (i:=i) (j:=j)
    (by rw [xi]; exact one_ne_zero) yi (by rw [yj]; exact one_ne_zero)

theorem regular_size (a : Alt A) (b : RowBasis (clip A J) D) (L : BorderedLine A J f) :
    Reg A (mask D) ∧ mask D ⊆ J ∧ J.card ≤ (mask D).card + 2 := by
  have h := defect a b L
  have q := card_sdiff_add_card_eq_card (selected b)
  exact ⟨regular_prefix a b,selected b,by omega⟩

end
end FastLDMI.Odd
