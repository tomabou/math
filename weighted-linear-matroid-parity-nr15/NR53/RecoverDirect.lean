import NR53.RecoverBypass
import NR53.RecoverFees

/-! The same two physical axes and label can still be read as an ordinary leaf after a unary contraction. A change of pivot may change the sign. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}
variable {D : Type} [DecidableEq D] {A : Tagged F I D} {m : D} {i k : I}

section

def Direct (A : Tagged F I D) (m : D) (L : Set I) :=
  ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Has (A {m}) j 0 (axis F i)

omit [Fintype I] in
theorem Has.reverse (h : Has P j 0 (axis F i)) : Has P i 0 (axis F j) := by
  obtain ⟨w,b,x,c,t,f⟩ := h
  refine ⟨w,b,x,-c,neg_ne_zero.mpr t,?_⟩
  simp only [blade,zero_smul,zero_add,basisElt] at f ⊢
  rw [gen_swap,smul_neg,neg_smul,neg_neg]
  exact f

theorem Has.at_tip (h : Has P j 0 (axis F i)) (t : i ≠ j) (q : z i ≠ 0) :
    Shot P j z 0 ((z i)⁻¹ • axis F i) := by
  have g := tip (L:=Set.univ) (Set.mem_univ _) t q (fun _ => 0) (fun _ => 0)
  obtain ⟨w,b,x,c,r,u⟩ := h
  refine ⟨⟨w,b,x,c*z i,mul_ne_zero r q,?_⟩,g.clear,g.unit⟩
  simp only [blade,zero_smul,zero_add,map_smul,mul_smul_comm,smul_smul,
    mul_assoc,mul_inv_cancel₀ q,mul_one]
  simpa [blade] using u

omit [Fintype I] [DecidableEq D] in
theorem direct_pair (m : D) (p s : I → ℤ) (j : I)
    (t : ∀ k ∈ L, k ≠ j → k = i) :
    Direct (ordinary F p s j L m) m L := by
  have u (k : I) (e : k ∈ L) (q : k ≠ j) :
      Has (ordinary F p s j L m {m}) j 0 (axis F k) := by
    refine ⟨_,_,_,(-1:F),neg_ne_zero.mpr one_ne_zero,Or.inr ⟨rfl,k,e,q,rfl,rfl,rfl,?_⟩⟩
    simp only [blade,zero_smul,zero_add,neg_smul,one_smul,basisElt]
    rw [gen_swap,neg_neg]
  intro l r k w v
  by_cases e : l = j
  · subst l;exact (u k w v.symm).reverse
  by_cases f : k = j
  · subst k;exact u l r e
  exact (v ((t l r e).trans (t k w f).symm)).elim

end

/-! Unary contractions keep the original pair label, even when both endpoints are on the same side. Only alternating identities are used. -/
section
variable {G : Family F I U} {R : Hubs G H} {a h : H}
  {Q : H → Tagged F I D} {B : Form F (I → F)} {f : I → F}

omit [Fintype I] [DecidableEq D] in
theorem from_pin (r : ∀ l ∈ L, l ≠ j → l = i)
    (t : ∀ k ∈ L, k ≠ j → Has (A {m}) j 0 (axis F k)) :
    Direct A m L := by
  intro u y k v q
  by_cases e : u = j
  · subst u; exact (t _ v q.symm).reverse
  by_cases p : k = j
  · subst k; exact t _ y e
  exact (q ((r _ y e).trans (r _ v p).symm)).elim

theorem Direct.forward [Fintype U] {E : R.Resolution} (y : Direct (Q h) m L)
    (d : E.together a h) (p : j ∈ L) (k : E.row a j = 1)
    (w : ∀ i ∈ L, G.B i j = 0) (r : ∀ l ∈ L, l ≠ j → l = i) :
    Direct (mount E a j f B Q) m L := by
  apply from_pin r
  intro l e z
  have u : Shot (Q h {m}) j (axis F l) 0 (axis F l) :=
    ⟨y l e j p z,by simp [axis,Ne.symm z],by simp [axis]⟩
  exact (u.forward (L:=L) (f:=f) (B:=B) d k w
    (fun i t => by simp [axis,show i ≠ l from fun g => t (g.symm ▸ e)])).has

end

end NR53.Wedge.Recover
