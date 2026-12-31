import NR53.OpenForm
import NR53.Simultaneous

/-! A product of parent choices lifts to a product on disjoint
sets of child slots. The map commutes with the one-source response. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {a : I → G} {A B : Form F (I → F)} {c d z v : I → F}
  {x y : Ext F (I → F)}
variable {U V : Type} {D : Family F I U} {R : Hubs D H}
  {C : Family F I V} {S : Hubs C G} {f : H → G}

section

omit [Fintype I] [DecidableEq I] in
theorem Mix.into {P : H → Set (Ext F (I → F))} {L T : Set H}
    (h : Mix P L x) (e : L ⊆ T) : Mix P T x := by
  induction h generalizing T with
  | empty => exact .empty _
  | take u q _ ih => exact .take (e u) q (ih (fun _ m => ⟨e m.1,m.2⟩))

omit [Fintype I] [DecidableEq I] in
theorem Mix.glue {P : H → Set (Ext F (I → F))} {L T J : Set H}
    (h : Mix P L x) (g : Mix P T y) (e : L ⊆ J) (m : T ⊆ J) (d : Disjoint L T) :
    Mix P J (x*y) := by
  induction h generalizing J with
  | empty => rw [one_mul]; exact g.into m
  | @take L k x z u q _ ih =>
    rw [mul_assoc]
    refine .take (e u) q (ih (fun _ v => ⟨e v.1,v.2⟩) ?_ (d.mono_left Set.sdiff_subset))
    intro i v
    refine ⟨m v,?_⟩
    rintro (rfl : i = k)
    exact Set.disjoint_left.mp d u v

abbrev Opening (_R : Hubs D H) (S : Hubs C G) :=
  SplitForm S.ofAxis (matrixForm D.form) (matrixForm C.form)

namespace Opening
variable (q : Opening R S)

def pieces (q : Opening R S) (f : H → G) (k : G) : Set (Ext F (I → F)) :=
  q.send '' {x | Mix (virtuals R) {h | f h = k} x}

theorem back {L : Set G} (par : ∀ i, f (R.ofAxis i) = S.ofAxis i)
    (h : Mix (pieces (R := R) (S := S) q f) L x) :
    ∃ z, Mix (virtuals R) (f ⁻¹' L) z ∧ q.send z = x := by
  induction h with
  | empty => exact ⟨_,.empty _,q.separates.one⟩
  | @take L k x y u v _ ih =>
    obtain ⟨w,m,rfl⟩ := v
    obtain ⟨z,t,rfl⟩ := ih
    change Mix (virtuals R) {h | f h = k} w at m
    refine ⟨_,m.glue t (fun i e => show f i ∈ L from (show f i = k from e).symm ▸ u) (fun _ e => e.1)
      (Set.disjoint_left.mpr fun _ h b => b.2 h),q.separates.mul (h := k) ?_ ?_⟩
    · exact m.owned (fun i e => (par i).symm.trans e)
    · exact t.owned (fun i e h => e.2 ((par i).trans h))

theorem response (e : q.adj C.c = D.c) (m : OnAxes Set.univ x) :
    readout S C.c (q.send x) = q.lift (readout R D.c x) := by
  ext i
  have h := q.test C.c (axis F i) m
  rw [e] at h
  change axis F i ⬝ᵥ readout S C.c (q.send x) = q.adj (axis F i) ⬝ᵥ readout R D.c x at h
  rw [axis_dot] at h
  rw [h,← axis_dot (q.lift _) i]
  exact (DFunLike.congr_fun (q.dual (axis F i)) _).symm

end Opening

end

/-! Keeping simultaneous surjectivity on the unreleased axes.
Only inclusion of response spaces is needed in this direction. -/
namespace Opening
variable (q : Opening R S)
  (par : ∀ i, f (R.ofAxis i) = S.ofAxis i)
  (e : q.adj C.c = D.c)

include par e

theorem subset [Fintype U] :
    Submodule.map (readout S C.c) (blends F (pieces q f) Set.univ) ≤
      Submodule.map q.lift (R.W univ D.c) := by
  rw [blends,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,m,rfl⟩
  obtain ⟨z,u,rfl⟩ := back q par m
  refine ⟨_,?_,(response q e (u.owned (fun _ _ => Set.mem_univ _))).symm⟩
  rw [← virtual_span R D.c Set.univ univ (fun _ => by simp)]
  exact ⟨z,u.member,rfl⟩

end Opening

end NR53.Wedge
