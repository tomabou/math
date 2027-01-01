import FastLDMI.Tier.Release

/-! # Restricting inverse fan operations to changed and unchanged regions -/


open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier
open Polar Bundle Arbor Motion
noncomputable section

variable {V U K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Book V K} {Y : Bin V K} {C D : V → Prop} {h i j : V}
  {M A N : Polar.Change V K} {e : U → V} {k : U} {q : V → ℤ}
  {x y : Store V K} {u θ : ℤ} {d : Decision V K} {f : V → K}


omit [Fintype V] in
theorem inside_local (x : Store V K) : LocalTo x.m (internal x) := by
  intro i j n
  by_contra v
  exact n (by simp [internal,v])


namespace Pending
variable (p : Pending P Y x M θ)
include p

theorem local_undo : Local x.m (recovered x M) :=
  ((Local.slide (inside_local x).neg).mul (Local.basis p.undo_ok.localForward)).mul p.localMap

theorem cut (s : Span (fun j => x.m j = x.m i) e) :
    block e (recovered x M) =
      slide (-(internal x).submatrix e e) * basis ((undo x).forward.submatrix e e) * block e M := by
  rw [recovered,block_right (p.localMap.outside (x.m i)) s,
    block_left ((Local.slide (inside_local x).neg).outside (x.m i)) s,
    block_slide s,block_basis (p.undo_ok.localForward.border (x.m i)) s p.undo_ok.unit]
  rfl

theorem agree (a : below x i = none) :
    Agrees (fun j => x.m j = x.m i) x.q x.q M (recovered x M) := by
  apply Agrees.of_sub (fun _ _ => rfl)
  intro U _ _ e s
  have b : (undo x).forward.submatrix e e = 1 := by
    ext j k
    simp [Decision.forward,Decision.mix,Decision.rate,undo,below_eq (show x.m (e k) = x.m i from s.mem _),
      a,one_apply,s.inj.eq_iff]
  have c : (internal x).submatrix e e = 0 := by
    ext j k
    simp [internal,below_eq (show x.m (e j) = x.m i from s.mem _),a]
  rw [p.cut s,b,c,neg_zero,slide_zero,basis_one,Matrix.one_mul,Matrix.one_mul]

theorem retract (s : Span (fun j => x.m j = x.m i) e)
    (a : below x i = some (y,f)) (n : f (x.m i) = 1)
    (v : FuseOn (fun j => x.m j = x.m i) (x.m i) f y.B M A) :
    block e (recovered x M) = block e A := by
  obtain ⟨k,b⟩ := s.fill _ (p.fixed i)
  have d : Borderless (fun j => x.m j = x.m i) (undo x).forward :=
    p.undo_ok.localForward.border _
  have r : (undo x).back.submatrix e e = fan k (f ∘ e) := by
    apply p.undo_ok.back_piece s b n
    intro j t
    have z : x.m j = x.m i := t
    simp [undo,below_eq z,a]
  have c : (internal x).submatrix e e = y.B.submatrix e e := by
    obtain ⟨_,t,_⟩ := p.opened a
    ext j h
    have w : x.m (e j) = x.m i := s.mem _
    have z : x.m (e h) = x.m i := s.mem _
    simp only [submatrix_apply,internal,of_apply,if_pos (w.trans z.symm),below_eq w,a,decoded]
    split
    · exact Eq.symm (by by_contra v; exact t.border _ _ w z v (by assumption))
    rfl
  rw [p.cut s,v s k b,c,fuse,← r,← p.undo_ok.inv,← d.sub_inv s p.undo_ok.unit,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (slide _),basis_mul,
    mul_nonsing_inv _ (d.unit s p.undo_ok.unit),basis_one,Matrix.mul_one,
    slide_mul,neg_add_cancel,slide_zero,Matrix.one_mul]

theorem recover_agrees (a : below x i = some (y,f)) (n : f (x.m i) = 1)
    (v : FuseOn (fun j => x.m j = x.m i) (x.m i) f y.B M A)
    (same : ∀ j, x.m j = x.m i → x.q j = y.q j) :
    Agrees (fun j => x.m j = x.m i) y.q x.q A (recovered x M) :=
  ⟨same,(Agrees.of_sub (C := fun j => x.m j = x.m i) (q := x.q)
    (fun _ _ => rfl) (fun s => p.retract s a n v)).2⟩

omit p [Fintype V] [DecidableEq V] [Field K] in
theorem scatter_on (a : below x i = some (y,f)) {j} (c : x.m j = x.m i) :
    scatter x j = y.m j := by simp [scatter,below_eq c,a]

omit [Fintype V] in
theorem released_region (a : below x i = some (y,f)) :
    (fun j => scatter x j = scatter x i) = region (fun j => x.m j = x.m i) y.m (y.m i) := by
  ext j
  by_cases e : x.m j = x.m i
  · simp [region,e,scatter_on a e,scatter_on a rfl]
  simp [region,e,p.apart e]



end Pending

end
end FastLDMI.Tier
