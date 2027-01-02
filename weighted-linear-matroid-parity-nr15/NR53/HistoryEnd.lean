import NR53.PlateView
import NR53.PlateParts
import NR53.HistoryWalk

/-! P.5. Starting with the *current* stack records only, build
an extension realizing the original chart on every principal
support. The bound here counts one wire per remaining node. -/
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
variable {t : ℕ}
open PlateUse

theorem Settlement.prior (q : Settlement A root s p h a B u) (z : Branch s p h a j d P t) :
    ∃ v, Settlement A root s (earlier a j d p) (previous a j d h) (pin a j d) (PlateUse.prior a j d B) v := by
  obtain ⟨v,y⟩ := z.prior_view q.view q.alt q.clean
  exact ⟨v,y,q.sign,z.shelf_down q.view.fixed q.shelf,z.valid_down q.valid,
    z.charged.alt.add (Board.single_alt q.alt _ _),z.prior_clean q.view q.clean⟩

end

/-! An exact weak certificate obtained from a settled, priced,
bipartite forest. This is a mathematical size bound before
the additional pivot-reuse argument. -/
section
variable {m l : ℕ} {D : Mat F m l} {w : Fin l → ℤ} {J : Selection l}
  {f : Fin l × Bool ≃ Fin n}

structure Represents (D : Mat F m l) (J : Selection l)
    (f : Fin l × Bool ≃ Fin n) (root : Fin n → Fin n) (A : Matrix (Fin n) (Fin n) F)
    (s : Fin n → ℤ) : Prop where
  basis : CompletePairs D J
  side : ∀ i, s (f i) = basisSide J i
  paired : ∀ i k, pairTag i = pairTag k → root (f i) = root (f k)
  bases : ∀ K, NonsingularOn A (f '' exchanged J K) ↔ CompletePairs D K

end

/-! Recovering a sheet from the actual final state of a
traversal, irrespective of the top-level labels. -/
section
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [DecidableEq F] {z : Cabinet F}
open Reprice
variable {K : Type} {τ : Task K n} {S : Finset K}
variable {m l : ℕ} {Y : Mat F m l} {w : Fin l → ℤ} {J : Selection l}
  {f : Fin l × Bool ≃ Fin n}
namespace History

omit [DecidableEq F] [Fintype U] in
theorem closed (m : History τ A s z S) (q : Stacked R z P) :
    ∃ u, Settlement A (Recording.label τ) s (evalAt n z.1.1.1.2) (piles n z)
      (Wedge.home R) D.B u := by
  obtain ⟨u,b⟩ := m.physical
  rw [(printed q.root.data).1,(printed q.root.data).2] at b
  refine ⟨u,b,?_,?_,m.depth,D.form,fun i k a => q.clean _ _ ((home_iff R _ _).mp a)⟩
  · intro i
    rw [← m.paint,Front.paint]
    split <;> simp
  intro j y
  have v := q.saved (R.ofAxis j)
  have e : R.hub (R.ofAxis j) = j := y
  rw [by_hub,e, m.paint] at v
  exact ⟨_,v⟩

end History
end

end NR53.Phys
