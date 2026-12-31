import NR53.PackPlan
import NR53.BookHandles

/-! The root writes only at address zero. Its materialized ordinary answer cannot affect any positive-address descendant. The directory quantifier is eliminated using local accessibility. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Rack
variable {π σ : Fin x.n → ℤ} {v : Mem ℤ} {c : Mem ℕ} {d : Deck}
open Recovery.Book Recovery.Extract
variable {g : Grid F} {p m : ℕ} {a : Mem Pointer} {B : Recovery.Book F}
variable {b : Argument F} {r : Register F} {z : Region} {f : ℕ → Option z.H}
  {y : Ordinary.Answer}
open Wedge Recover
variable [DecidableEq F] {Q : H → Tagged F (Fin x.n) (Fin r.1.2)}
  {cost : Fin r.1.2 → ℤ} {A : Form F (Fin x.n → F)} {L : H → Set (Fin r.1.2)}

structure Children (x : Board) (r : Register F) (z : Region)
    {D : Skew.Family F (Fin x.n) U} (R : Hubs D H) (S : Set H) (π σ : Fin x.n → ℤ)
    (Q : H → Tagged F (Fin x.n) (Fin r.1.2)) (f : ℕ → Option z.H) : Prop where
  fits : Fits x r z f
  odd : ∀ i, σ i % 2 = 1
  star : ∀ k ∈ S, Realizes π σ (forget (Q k)) (stars F (R.hub k) {i | R.ofAxis i = k})
  valid : ∀ u, R.tag u ∈ S →
    Book.available (Q (R.tag u)) (R.hub (R.tag u)) {i | R.ofAxis i = R.tag u} π σ
      (r.2.2.1 (R.hub (R.tag u)).val) ((f (R.tip u).val).map z.atNode)
      r.1.1 r.2.2.2 {j | j ≠ 0}

omit [DecidableEq F] in
theorem prior (x : Board) (r : Register F) (g : Grid F) (y : Ordinary.Answer) :
    Set.EqOn r.2.2.2 (feed (x.packet g r) y).1.2.2 {j | j ≠ 0} := by
  intro i h
  change i ≠ 0 at h
  change r.2.2.2 i = store (store r.2.2.2 0 _) 0 _ i
  simp [store,h]

theorem Children.branches (h : Children x r z R S π σ Q f) (g : Grid F) :
    Branches.{1} x g r z R S π σ Q := by
  refine ⟨f,h.fits,fun y => ⟨_,atlas F,in_budget,in_origin,?_⟩⟩
  apply at_top (a:=feed (x.packet g r) y) h.odd h.star
  intro u e
  rw [link_feed,x.link_at]
  exact h.valid _ e _ (prior x r g y)

end NR53.Packing
