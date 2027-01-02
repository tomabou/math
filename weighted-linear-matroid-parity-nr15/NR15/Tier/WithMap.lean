import NR15.Tier.Contact

/-! Expose the exact coordinate map of a pop alongside its view. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}

theorem View.withMap (q : View A root h a B u) (f : ∀ i, b (b i) = b i)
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

namespace Released
variable (z : Peel R s p h P o)

include z

theorem withMap (q : View A root h (Wedge.home R) D.B u) (r : NoInside R D.B) :
    ∃ v, View A root z.pile (Wedge.home z.hubs) z.mat v ∧ ∀ i, u i = z.L (v i) := by
  change ∃ v, View A root z.pile z.pin z.mat v ∧ ∀ i, u i = z.L (v i)
  have parent (i) : Wedge.home R (z.pin i) = Wedge.home R i := congrArg R.hub (z.parent i)
  refine q.withMap z.fixed parent ?_ (off z)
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

end NR53.Phys
