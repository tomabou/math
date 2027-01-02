import NR53.UncutBasis
import NR53.Settlement

/-! Recover a unit vector from the coordinates of its own tree. At a positive node, the child supplies a preimage up to an addition at the center. The center itself has zero coefficient. -/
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

variable {P : FamilyOut F (Fin n)}

theorem tree_onto (q : Shelf s p h j L P) (v : ∀ i ∈ L, TrueDepth (h i))
    (y : Tree A root h j L u) (i : Fin n) (e : i ∈ L) :
    ∃ x, Within L x ∧ colsMap u x = axis F i := by
  induction q generalizing u i with
  | @flat p h j L P m _ b _ =>
    cases y with
    | leaf _ _ _ _ g =>
      exact ⟨_,Within.simple e,(colsMap_axis u i).trans (g i e)⟩
    | node _ _ _ t _ _ _ =>
      exact False.elim ((t.exists_at i e).ne' ((v i e).head.mp (b i e)))
  | @high p h j L P d a m _ _ _ _ t r _ _ _ ih =>
    obtain ⟨u₀,b⟩ := y.opened t r
    have old (l) (g : l ∈ L) : TrueDepth (d.old l) := by
      have q := t.from_old l g
      exact ((v l g).below.pop (t.exists_at l g)).same
        ⟨q.len.symm,q.height.symm,fun m hm => (q.cells m (by rwa [q.height])).symm⟩
    have inv (l : Fin n) (g : l ∈ L) :
        ∃ x, Within L x ∧ colsMap u x = d.lift j (axis F l) := by
      have k := r.child l g
      obtain ⟨x,hx,yx⟩ := ih _ k (fun i y => old _ (r.subset _ k y)) (b.trees _ k) l rfl
      have w := hx.widen (r.subset _ k)
      refine ⟨x,w,?_⟩
      rw [← yx]
      apply w.same (M:=colsMap u) (N:=(d.lift j).comp (colsMap u₀))
      intro a e
      rw [LinearMap.comp_apply,colsMap_axis,colsMap_axis,b.entry a e]
    obtain ⟨x,hx,yx⟩ := inv i e
    obtain ⟨z,hz,yz⟩ := inv j m
    refine ⟨x - d.scalar i • z,?_,?_⟩
    · exact (confined F L).sub_mem hx ((confined F L).smul_mem (d.scalar i) hz)
    · rw [map_sub,map_smul,yx,yz,Plate.axis_at,Plate.axis_at,r.pinned,zero_smul,add_zero,
        add_sub_cancel_right]

theorem columns_injective (q : View A root h a B u)
    (r : ∀ j, a j = j → ∃ P, Shelf s p h j {i | a i = j} P)
    (t : ∀ i, TrueDepth (h i)) : Function.Injective (colsMap u) := by
  apply LinearMap.injective_iff_surjective.mpr
  have e (i : Fin n) : ∃ x, colsMap u x = axis F i := by
    obtain ⟨P,b⟩ := r _ (q.fixed i)
    obtain ⟨x,_,k⟩ := tree_onto b (fun i _ => t i) (q.here i) i rfl
    exact ⟨x,k⟩
  choose z g using e
  intro x
  refine ⟨∑ i, x i • z i,?_⟩
  simp only [map_sum,map_smul,g,columns]

end NR53.Phys
