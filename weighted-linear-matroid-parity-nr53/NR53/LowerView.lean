import NR53.ForestView
import NR53.BranchOpen

/-! A local release exposes the same original axes. Unchanged
groups and opened groups use the same view at the next level. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

section
variable {d : Plate F n} {P : FamilyOut F (Fin n)}
  {K : Matrix (Fin n) (Fin n) F}

structure Lower (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n)
    (h' : Fin n → Pile F) (L : Set (Fin n)) (b : Fin n → Fin n)
    (C : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (u v : Fin n → Fin n → F) : Prop where
  group : ∀ k ∈ L, b k = k → Tree A root h' k {i | b i = k} v
  cross : ∀ i ∈ L, ∀ k ∈ L, b i ≠ b k → A i k = v i ⬝ᵥ C *ᵥ v k
  sends : ∀ i ∈ L, u i = M (v i)

theorem View.same_lower (q : View A root h a B u) (f : a j = j)
    (r : ∀ i, b i = j ↔ a i = j)
    (m : ∀ i, a i = j → M (axis F i) = axis F i)
    (w : ∀ i, a i = j → Pile.Same (h i) (h' i)) :
    Lower A root h' {i | a i = j} b C M u u := by
  have t := q.trees j f
  refine ⟨?_,?_,?_⟩
  · intro k y v
    have e : k = j := v.symm.trans ((r k).mpr y)
    subst k
    rw [Set.ext r]
    exact t.change (fun i z => Or.inr (w _ z)) (fun _ _ => rfl)
  · intro i y k z v
    exact (v (((r i).mpr y).trans ((r k).mpr z).symm)).elim
  · intro i y
    exact (t.local_row _ y).same (M := LinearMap.id) (fun i v => (m i v).symm)

theorem Tree.lower (q : Tree A root h j L u) (m : d.Points h L) (p : d.Inside s j L P)
    (e : ∀ i ∈ L, b i = d.pin i)
    (f : ∀ k ∈ L, b k = k → {i | b i = k} = d.cell k)
    (w : ∀ i ∈ L, Pile.Same (d.old i) (h' i))
    (g : ∀ i ∈ L, M (axis F i) = d.lift j (axis F i))
    (l : ∀ i ∈ L, ∀ k ∈ L, C i k = d.K i k) :
    ∃ v, Lower A root h' L b C M u v := by
  obtain ⟨v,o⟩ := q.opened m p
  have z (i) (a : i ∈ L) : Within L (v i) :=
    ((o.trees _ (p.child i a)).local_row i rfl).widen (p.subset _ (p.child i a))
  refine ⟨v,?_,?_,?_⟩
  · intro k r y
    rw [f k r y]
    have a : k ∈ centers d.pin L := ⟨r,(e k r).symm.trans y⟩
    exact (o.trees k a).change (fun i b => Or.inr (w i (p.subset k a b))) (fun _ _ => rfl)
  · intro i a k b u
    rw [o.cross i a k b (by rwa [← e i a,← e k b])]
    exact ((z i a).local_eq (z k b) l).symm
  · intro i a
    rw [o.entry i a]
    exact ((z i a).same g).symm

end

/-! Assemble independently restored regions. Cross-region
entries are evaluated on the same change of basis. -/
theorem View.descend (q : View A root h a B u) (f : ∀ i, b (b i) = b i)
    (y : ∀ i, a (b i) = a i)
    (l : ∀ j, a j = j → ∃ v, Lower A root h' {i | a i = j} b C M u v)
    (e : ∀ i k, a i ≠ a k → C i k = M (axis F i) ⬝ᵥ B *ᵥ M (axis F k)) :
    ∃ v, View A root h' b C v := by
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
  refine ⟨z,f,t,?_⟩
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

end NR53.Phys
