import NR15.Tier.GdClerk
import NR15.Tier.GcFold
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}

open Rescan.Period Rescan.Period.Partition Finset Phys Wedge Wedge.Recover
open scoped Classical
variable {L D : Set (Fin n)} {part : Rescan.Period.Partition n}

open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
variable [DecidableEq F] {h : Plan n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}


structure Packed (h : Plan n u) (t : ℕ) (L : Set (Fin n))
    (P : FamilyOut F (Fin n)) (A₀ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))) : Prop where
  layout : ∃ part : Rescan.Period.Partition n, Layout u t part
  whole : Whole u t L
  data : ∃ (Θ : Fin n → Tagged F (Fin n) (Fin n)) (D : Fin n → Option (Fin u.1.2.1)),
    Glued Θ (leaders u t L) L A₀ P ∧
    ∀ i ∈ leaders u t L, Clerk h t i (cell u t i) (Θ i) (D i)

namespace Packed

theorem void (r : Layout u t part) (h : Plan n u) :
    Packed h t ∅ (neutral F (Fin n)) (LinearEquiv.refl _ _) := by
  refine ⟨⟨_,r⟩,fun _ e => e.elim,fun _ _ _ _ _ _ => False,fun _ => none,?_,?_⟩
  · rw [show leaders u t (∅ : Set (Fin n)) = ∅ by ext;simp [leaders]]
    exact Glued.void
  · exact fun _ e => e.1.elim

theorem single (r : Layout u t part) (s : cell u t a = L) (v : a ∈ L)
    (c : Clerk h t a L (physical L A₀ P) d)
    (f : forget (physical L A₀ P) = P) : Packed h t L P A₀ := by
  have e : leaders u t L = {a} := by
    ext i
    refine ⟨fun z => ?_,fun z => ?_⟩
    · have k : i ∈ cell u t a := by rw [s]; exact z.1
      exact Fin.ext (z.2.symm.trans k)
    · have eq : i = a := z
      subst i
      exact ⟨v,show a ∈ cell u t a from s.symm ▸ v⟩
  have w : Whole u t L := by
    rw [← s]
    exact fun _ m _ e => e.symm.trans m
  refine ⟨⟨_,r⟩,w,fun _ => physical L A₀ P,fun _ => d,?_,?_⟩
  · rw [e];exact Glued.single rfl c.zero f
  · rw [e,Set.forall_mem_singleton,s]
    exact c

theorem after (v : Packed h t L P A₀) (m : Away u t p L)
    (w : ∃ part : Rescan.Period.Partition n, Layout u p part) :
    Packed h p L P A₀ := by
  obtain ⟨_,l⟩ := v.layout
  obtain ⟨Q,d,j,f⟩ := v.data
  refine ⟨w,m.whole h l v.whole,Q,d,?_,?_⟩
  · rw [m.headings h]
    exact j
  · rw [m.headings h]
    intro i g
    have z := v.whole.contained g
    rw [m.steady h g.1 z]
    exact (f _ g).after (m.shrink z) g.2

theorem merge (v : Packed h t L P A₀) (b : Packed h t D R A₁)
    (e : Disjoint L D) (c : Confined A₀ L) (l : Confined A₁ D) :
    Packed h t (L ∪ D) (combine P R) (A₀.trans A₁) := by
  obtain ⟨Q,d,j,f⟩ := v.data
  obtain ⟨Q',d',j',f'⟩ := b.data
  let Θ := fun i => if i ∈ L then Q i else Q' i
  let a := fun i => if i ∈ L then d i else d' i
  have k : leaders u t (L ∪ D) = leaders u t L ∪ leaders u t D := by
    ext i;simp [leaders,or_and_right]
  have r : ∀ i ∈ leaders u t (L ∪ D), Clerk h t i (cell u t i) (Θ i) (a i) := by
    rw [k]
    rintro i (g|g)
    · simp only [Θ,a,ite_eq_left g.1];exact f _ g
    · have o := Set.disjoint_left.mp e.symm g.1
      simp only [Θ,a,ite_eq_right o];exact f' _ g
  refine ⟨v.layout,v.whole.union b.whole,Θ,a,?_,r⟩
  rw [k] at r ⊢
  have y : Glued Θ (leaders u t L) L A₀ P :=
    j.rename id id (fun i z => ⟨z,rfl,(ite_eq_left z.1).symm⟩) fun i z => ⟨z,rfl⟩
  have y' : Glued Θ (leaders u t D) D A₁ R :=
    j'.rename id id (fun i z => ⟨z,rfl,(ite_eq_right (Set.disjoint_left.mp e.symm z.1)).symm⟩)
      fun i z => ⟨z,rfl⟩
  apply y.merge y' c l e (Set.disjoint_left.mpr fun _ g t => Set.disjoint_left.mp e g.1 t.1)
  exact check_tags (p:=payline u t) (s:=voice u) (sign_odd _)
    (fun _ e => ⟨_,(r _ e).star _ _ Matches.all⟩)

end Packed
end NR53.Recovery.Mid.Fir

