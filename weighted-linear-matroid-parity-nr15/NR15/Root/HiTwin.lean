import NR53.ForestView

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Twig
open NR53.Phys NR53.Front NR53.Wedge NR53.Skew Matrix
variable {F : Type} [Field F] {n : ℕ}
  {A B C D K : Matrix (Fin n) (Fin n) F} {j i k : Fin n} {L : Set (Fin n)}
  {r s a : Fin n → Fin n} {h g : Fin n → Pile F}
  {u v : Fin n → Fin n → F} {d e : Plate F n}

theorem symmetric {f g : Pile F} (m : f.Same g) : g.Same f :=
  ⟨m.len.symm,m.height.symm,fun i a => (m.cells i (a.trans_eq m.height.symm)).symm⟩

theorem descend (p : d.Points h L) (q : e.Points h L) (m : i ∈ L) : d.pin i = e.pin i :=
  Fin.ext ((p.head _ m).symm.trans (q.head _ m))

theorem sections (p : d.Points h L) (q : e.Points h L)
    (c : ∀ i ∈ L, d.pin i ∈ centers d.pin L)
    (c' : ∀ i ∈ L, e.pin i ∈ centers e.pin L)
    (b : ∀ k ∈ centers d.pin L, d.cell k ⊆ L)
    (b' : ∀ k ∈ centers e.pin L, e.cell k ⊆ L) (m : i ∈ L) :
    d.cell (d.pin i) = e.cell (e.pin i) := by
  ext j
  constructor
  · intro r
    exact (descend p q (b _ (c i m) r)).symm.trans (Eq.trans r (descend p q m))
  intro r
  exact (descend p q (b' _ (c' i m) r)).trans (Eq.trans r (descend p q m).symm)

theorem together (x : Tree A r h j L u) (y : Tree B s h j L v) :
    (∀ i ∈ L, u i = v i) ∧ ∀ i ∈ L, ∀ k ∈ L, A i k = B i k := by
  induction x generalizing v with
  | leaf z _ m w t =>
    cases y with
    | leaf _ _ _ w' t' =>
      exact ⟨fun i a => (t _ a).trans (t' _ a).symm,
        fun i a k b => (w i a k b).trans (w' i a k b).symm⟩
    | node _ _ _ q => exact False.elim ((m _ z).not_gt (q.exists_at _ z))
  | @node h j L u u₀ d z c b p trees w t ih =>
    cases y with
    | leaf _ _ m => exact False.elim ((m _ z).not_gt (p.exists_at _ z))
    | @node _ _ _ _ v₀ e _ c' b' q tr w' t' =>
      have l (i : Fin n) (m : i ∈ L) : Within L (u₀ i) :=
        ((trees _ (c _ m)).local_row i rfl).widen (b _ (c _ m))
      have o (i : Fin n) (m : i ∈ L) : u₀ i = v₀ i ∧
          ∀ k ∈ d.cell (d.pin i), A i k = B i k := by
        have r₀ := tr _ (c' _ m)
        rw [← sections p q c c' b b' m,← descend p q m] at r₀
        have w₀ := ih _ (c _ m) (v:=v₀) (r₀.change (fun k a => Or.inr
          ((q.from_old _ (b _ (c _ m) a)).trans (symmetric (p.from_old _ (b _ (c _ m) a)))))
          (fun _ _ => rfl))
        exact ⟨w₀.1 i rfl,w₀.2 i rfl⟩
      constructor
      · intro i m
        rw [t i m,t' i m,← (o i m).1]
        apply (l i m).same
        intro k a
        rw [Plate.axis_at,Plate.axis_at,← p.coeff k a,← q.coeff k a]
      intro i m k a
      by_cases g : d.pin i = d.pin k
      · exact (o i m).2 k g.symm
      have g' : e.pin i ≠ e.pin k := by rwa [← descend p q m,← descend p q a]
      rw [w i m k a g,w' i m k a g',← (o i m).1,← (o k a).1]
      exact (l i m).local_eq (l k a) (fun _ y _ z =>
        (p.entry _ y _ z).symm.trans (q.entry _ y _ z))

theorem single (x : View A r h a C u) (y : View B s h a C v) :
    u = v ∧ A = B := by
  have t : u = v := funext fun i => (together (x.here i) (y.here i)).1 _ rfl
  subst v
  refine ⟨rfl,?_⟩
  ext i k
  by_cases b : a i = a k
  · exact (together (x.here i) (y.here i)).2 i rfl k b.symm
  exact (x.cross i k b).trans (y.cross i k b).symm

end Twig
end NR15.Root.High
