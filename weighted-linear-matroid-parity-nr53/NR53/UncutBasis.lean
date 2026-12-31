import NR53.RealTrace

/-! When one layer opens the lifted columns before the opening are the images of the restored columns under the actual shear. Retain this identity along with the restored forest. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

section

theorem View.descend_columns (q : View A root h a B u) (f : ∀ i, b (b i) = b i)
    (y : ∀ i, a (b i) = a i)
    (l : ∀ j, a j = j → ∃ v, Lower A root h' {i | a i = j} b C M u v)
    (e : ∀ i k, a i ≠ a k → C i k = M (axis F i) ⬝ᵥ B *ᵥ M (axis F k)) :
    ∃ v, View A root h' b C v ∧ ∀ i, u i = M (v i) := by
  choose! g v using l
  let z (i) := g (a i) i
  have t (i) (w : b i = i) : Tree A root h' i {j | b j = i} z := by
    apply ((v _ (q.fixed i)).group i rfl w).change (fun _ _ => Or.inl rfl)
    intro j u
    have p : a j = a i := (y j).symm.trans (congrArg a u)
    simp only [z,p]
  have near (i) : Within {j | a j = a i} (z i) := by
    apply ((t _ (f i)).local_row i rfl).widen
    exact fun j w => (y j).symm.trans ((congrArg a w).trans (y i))
  have s (i) : u i = M (z i) := (v _ (q.fixed i)).sends i rfl
  refine ⟨z,⟨f,t,?_⟩,s⟩
  intro i k w
  by_cases g' : a i = a k
  · have r := (v _ (q.fixed k)).cross i g' k rfl w
    simp only [z,g']
    exact r
  rw [q.cross i k g',s i,s k]
  symm
  apply (near i).pairing (near k)
  intro l c m d
  exact e l m (fun p => g' ((Eq.symm c).trans (p.trans d)))

variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}

namespace Released
variable (z : Peel R s p h P o)
include z

theorem full_view (q : View A root h (Wedge.home R) D.B u) (r : NoInside R D.B) :
    ∃ v, View A root z.pile (Wedge.home z.hubs) z.mat v ∧ ∀ i, u i = z.L (v i) := by
  change ∃ v, View A root z.pile z.pin z.mat v ∧ ∀ i, u i = z.L (v i)
  have parent (i) : Wedge.home R (z.pin i) = Wedge.home R i := congrArg R.hub (z.parent i)
  refine q.descend_columns z.fixed parent ?_ (off z)
  intro j y
  have part (i) (e : Wedge.home R i = j) : R.ofAxis i = R.ofAxis j :=
    (home_iff _ _ _).mp (e.trans y.symm)
  by_cases w : o (R.ofAxis j)
  · obtain ⟨m,a⟩ := whole z w y
    apply (q.trees j y).lower m a
    · intro i e
      rw [Peel.pin,part i e]
    · intro k e b
      have x := z.child ⟨k,b⟩
      simp only [Peel.name,Subtype.mk.injEq,part k e] at x
      exact x
    · intro i e
      rw [← part i e]; exact z.past i
    · intro i e
      change Wedge.home R i = j at e
      rw [Peel.L,offset_axis,Plate.axis_at,e,Peel.coeff,part i e]
    · intro i e k f
      rw [same z r i k ((part i e).trans (part k f).symm),part i e]
  have g (i) (e : Wedge.home R i = j) := kept z (i := i) (by rwa [part i e])
  refine ⟨u,q.same_lower y ?_ (fun i u => (g i u).2.1) (fun i u => (g i u).2.2)⟩
  intro i
  constructor
  · intro l
    exact (parent i).symm.trans ((congrArg (Wedge.home R) l).trans y)
  intro l
  exact (g i l).1.trans l

end Released

end

/-! A full matrix stores internal entries. On each block of the current partition the recorded column transformation is an automorphism. Thus agreement of the two pulled-back matrices implies actual entry agreement off the blocks. -/
section

def confined (F : Type) [Field F] (L : Set (Fin n)) : Submodule F (Fin n → F) where
  carrier := {x | Within L x}
  zero_mem' := fun _ t => (t rfl).elim
  add_mem' := by
    intro x y g f i b
    by_cases l : x i = 0
    · exact f i (by simpa [l] using b)
    exact g i l
  smul_mem' := by
    intro v x f i b
    exact f i (by intro t;apply b;simp [t])

def colsMap (u : Fin n → Fin n → F) : (Fin n → F) →ₗ[F] (Fin n → F) :=
  Matrix.toLin' (Matrix.of fun i j => u j i)

theorem colsMap_axis (u : Fin n → Fin n → F) (i : Fin n) :
    colsMap u (axis F i) = u i := by
  ext j
  rw [colsMap,Matrix.toLin'_apply]
  exact dot_axis _ _

structure Uncut (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n)
    (h : Fin n → Pile F) (a : Fin n → Fin n) (B C : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  chart : View A root h a B (fun i => M (axis F i))
  inject : Function.Injective M
  all : ∀ i k, A i k = M (axis F i) ⬝ᵥ C *ᵥ M (axis F k)

namespace Uncut
variable (q : Uncut A root h a B C M)
include q

theorem preimage (i : Fin n) :
    ∃ x, Within {j | a j = a i} x ∧ M x = axis F i := by
  let S := confined F {j | a j = a i}
  have stable : ∀ x ∈ S, M x ∈ S := by
    intro x t
    refine Within.applied (M:=M) t (fun j l => ?_)
    exact (q.chart.support j).widen (fun k p =>
      (show a k = a j from p).trans l)
  let f : S →ₗ[F] S := M.restrict stable
  have y : Function.Injective f := fun _ _ e => Subtype.ext (q.inject (congrArg Subtype.val e))
  have p : axis F i ∈ S := Within.simple (L:={j | a j = a i}) rfl
  obtain ⟨z,m⟩ := LinearMap.surjective_of_injective y ⟨_,p⟩
  exact ⟨z.val,z.property,congrArg Subtype.val m⟩

theorem exterior (d : a i ≠ a k) : C i k = B i k := by
  obtain ⟨x,f,p⟩ := q.preimage i
  obtain ⟨y,g,s⟩ := q.preimage k
  have l := f.pairing g (M:=M) (A:=A) (B:=C) (fun i _ k _ => q.all i k)
  have b := f.pairing g (M:=M) (A:=A) (B:=B)
    (fun j h r t => q.chart.cross j r (by rw [show a j = a i from h,show a r = a k from t];exact d))
  have e := l.symm.trans b
  rw [p,s,axis_dot,axis_dot] at e
  change C i ⬝ᵥ axis F k = B i ⬝ᵥ axis F k at e
  rwa [dot_axis,dot_axis] at e

end Uncut

end

end NR53.Phys
