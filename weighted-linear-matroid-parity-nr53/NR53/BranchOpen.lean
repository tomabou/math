import NR53.AxisTree

/-! The upper frame fixes the child names and their mutual
contacts. Thus any valid interpretation of that same frame
reopens the same physical forms. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {d : Plate F n} {P : FamilyOut F (Fin n)}
structure Children (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n)
    (j : Fin n) (L : Set (Fin n)) (d : Plate F n) (u v : Fin n → Fin n → F) : Prop where
  trees : ∀ k ∈ centers d.pin L, Tree A root d.old k (d.cell k) v
  cross : ∀ i ∈ L, ∀ k ∈ L, d.pin i ≠ d.pin k → A i k = v i ⬝ᵥ d.K *ᵥ v k
  entry : ∀ i ∈ L, u i = d.lift j (v i)

theorem Tree.opened (q : Tree A root h j L u) (m : d.Points h L) (p : d.Inside s j L P) :
    ∃ v, Children A root j L d u v := by
  cases q with
  | leaf g _ b _ _ =>
    have := m.exists_at j g
    rw [b _ g] at this
    omega
  | @node h j L u v f g a y r z k e =>
    have b (i) (w : i ∈ L) : f.pin i = d.pin i :=
      Fin.ext ((r.head i w).symm.trans (m.head i w))
    have w (i) (l : i ∈ centers d.pin L) : i ∈ centers f.pin L :=
      ⟨l.1,(b i l.1).trans l.2⟩
    have t (i) (l : i ∈ centers d.pin L) : d.cell i = f.cell i := by
      ext x
      constructor
      · intro u
        exact (b x (p.subset i l u)).trans u
      · intro u
        exact (b x (y i (w _ l) u)).symm.trans u
    have vL (i) (l : i ∈ L) : Within L (v i) :=
      ((z _ (a i l)).local_row i rfl).widen (y _ (a i l))
    refine ⟨v,?_,?_,?_⟩
    · intro i l
      rw [t i l]
      apply (z i (w i l)).change _ (fun _ _ => rfl)
      intro x c
      have u := y i (w _ l) c
      have l₁ := r.from_old x u
      have l₂ := m.from_old x u
      right
      exact l₁.trans ⟨l₂.len.symm,l₂.height.symm,
        fun i g => (l₂.cells i (by rwa [l₂.height])).symm⟩
    · intro i l j u x
      rw [k i l j u (by rwa [b i l,b j u])]
      exact (vL i l).local_eq (vL j u) (fun b y c n => (r.entry b y c n).symm.trans (m.entry b y c n))
    · intro i l
      rw [e i l]
      apply (vL i l).same
      intro x w
      rw [Plate.axis_at,Plate.axis_at,← r.coeff x w,m.coeff x w]

end NR53.Phys
