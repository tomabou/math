import NR15.Root.HiTwin
import NR53.UncutSpan

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Twig
open NR53.Phys NR53.Front NR53.Wedge NR53.Skew Matrix

variable {F : Type} [Field F] [DecidableEq F] {n b g t : ℕ}
  {A B C D K : Matrix (Fin n) (Fin n) F} {j i k : Fin n} {L G : Set (Fin n)}
  {r s a : Fin n → Fin n} {h h' : Fin n → Pile F}
  {u v u' v' : Fin n → Fin n → F} {d e : Plate F n}
  {p q z w : Fin n → ℤ} {P Q : FamilyOut F (Fin n)}
  {x y : Cabinet F}


variable {f f' f₀ f₁ : Pile F}

structure Clone (f f' : Pile F) : Prop where
  height : f.2.1 = f'.2.1
  head : ∀ k < f.2.1, (f.2.2 k).2.1 = (f'.2.2 k).2.1
  coefficient : ∀ k < f.2.1, (f.2.2 k).2.2.1 = (f'.2.2 k).2.2.1

theorem Clone.to_old (r : Clone f f') (a : f₀.Same f.pop) (b : f₁.Same f'.pop) :
    Clone f₀ f₁ := by
  have v : f₀.2.1 = f.2.1 - 1 := a.height
  have w : f₁.2.1 = f'.2.1 - 1 := b.height
  have e : f₀.2.1 = f₁.2.1 := by rw [v,w,r.height]
  refine ⟨e,?_,?_⟩
  · intro k m
    rw [a.cells k m,b.cells k (m.trans_eq e)]
    exact r.head k ((m.trans_eq v).trans_le (Nat.sub_le ..))
  intro k m
  rw [a.cells k m,b.cells k (m.trans_eq e)]
  exact r.coefficient k ((m.trans_eq v).trans_le (Nat.sub_le ..))

theorem Clone.pin (c : Clone f f') (e : 0 < f.2.1) : f.top.2.1 = f'.top.2.1 := by
  change (f.2.2 (f.2.1-1)).2.1 = (f'.2.2 (f'.2.1-1)).2.1
  rw [c.head _ (Nat.sub_lt e (by decide)),c.height]

theorem Clone.coeff (c : Clone f f') (e : 0 < f.2.1) : f.top.2.2.1 = f'.top.2.2.1 := by
  change (f.2.2 (f.2.1-1)).2.2.1 = (f'.2.2 (f'.2.1-1)).2.2.1
  rw [c.coefficient _ (Nat.sub_lt e (by decide)),c.height]

structure Parallel (d e : Plate F n) (L : Set (Fin n)) : Prop where
  pin : ∀ i ∈ L, d.pin i = e.pin i
  scalar : ∀ i ∈ L, d.scalar i = e.scalar i
  old : ∀ i ∈ L, Clone (d.old i) (e.old i)

theorem parallel (p : d.Points h L) (q : e.Points h' L)
    (a : ∀ i ∈ L, Clone (h i) (h' i)) : Parallel d e L := by
  refine ⟨fun i m => ?_,fun i m => ?_,fun i m => (a i m).to_old (p.from_old _ m) (q.from_old _ m)⟩
  · exact Fin.ext ((p.head i m).symm.trans (((a i m).pin (p.exists_at i m)).trans (q.head _ m)))
  exact (p.coeff i m).symm.trans (((a i m).coeff (p.exists_at i m)).trans (q.coeff _ m))

theorem Parallel.zone (m : Parallel d e L)
    (b : ∀ k ∈ centers d.pin L, d.cell k ⊆ L)
    (b' : ∀ k ∈ centers e.pin L, e.cell k ⊆ L)
    (a : k ∈ centers d.pin L) : k ∈ centers e.pin L ∧ d.cell k = e.cell k := by
  have w : k ∈ centers e.pin L := ⟨a.1,(m.pin k a.1).symm.trans a.2⟩
  refine ⟨w,Set.ext (fun i => ⟨fun h => (m.pin i (b _ a h)).symm.trans h,
    fun h => (m.pin i (b' _ w h)).trans h⟩)⟩

theorem responses (a : Tree A r h j L u) (b₀ : Tree B s h' j L v)
    (c₀ : ∀ i ∈ L, Clone (h i) (h' i)) :
    ∀ i ∈ L, u i = v i := by
  induction a generalizing h' v with
  | leaf z _ m _ t =>
    cases b₀ with
    | leaf _ _ _ _ t' => exact fun i a => (t _ a).trans (t' _ a).symm
    | node _ _ _ q =>
      exact False.elim (((c₀ _ z).height.symm.trans (m _ z)).not_gt (q.exists_at _ z))
  | @node h j L u u₀ d z c b p trees _ t ih =>
    cases b₀ with
    | leaf _ _ m =>
      exact False.elim (((c₀ j z).height.trans (m _ z)).not_gt (p.exists_at _ z))
    | @node _ _ _ _ v₀ e _ c' b' q tr _ t' =>
      have a₀ := parallel p q c₀
      intro i w
      have o := c i w
      obtain ⟨r',m'⟩ := a₀.zone b b' o
      have t₀ := tr _ r'
      rw [← m'] at t₀
      have e₀ := ih _ o t₀ (fun k y => a₀.old k (b _ o y)) i rfl
      rw [t i w,t' i w,← e₀]
      apply (((trees _ o).local_row i rfl).widen (b _ o)).same
      intro k l
      rw [Plate.axis_at,Plate.axis_at,a₀.scalar k l]

end Twig
end NR15.Root.High
