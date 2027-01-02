import NR15.Tier.GePacked
import NR15.Tier.GfPorts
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

open Skew Matrix

variable {A : Form F (Fin n → F)}
  {d₀ : Fin n → Option (Fin u.1.2.1)}

structure Context (h : Plan n u) (t : ℕ) (part : Rescan.Period.Partition n)
    (L : Set (Fin n)) (P : FamilyOut F (Fin n))
    (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))
    (Θ : Fin n → Tagged F (Fin n) (Fin n))
    (d : Fin n → Option (Fin u.1.2.1)) : Prop where
  layout : Layout u t part
  whole : Whole u t L
  glued : Glued (fun j : part.Tops => Θ j.val) (part.active L) L A₀ P
  clerk : ∀ i ∈ part.active L, Clerk h t i.val (cell u t i.val) (Θ i.val) (d i.val)

theorem Packed.context (k : Packed h t L P A₀) :
    ∃ part Θ d, Context h t part L P A₀ Θ d := by
  obtain ⟨part,q⟩ := k.layout
  obtain ⟨Θ,d,g,s⟩ := k.data
  refine ⟨part,Θ,d,q,k.whole,?_,fun _ r => s _ (q.leader _ r)⟩
  apply g.rename part.name Subtype.val
  · intro i e
    rw [q.names] at e
    have y : (part.name i).val = i := e.2
    exact ⟨(k.whole.fiber q i).mpr e.1,y,(congrArg Θ y).symm⟩
  · intro i e
    exact ⟨q.leader i e,Subtype.ext i.property⟩

namespace Context
variable (c : Context h t part L P A₀ Θ d₀)
include c

theorem star (r : Matches u t L f σ) (j : part.Tops) (q : j ∈ part.active L) :
    Realizes f σ (forget (Θ j.val)) (stars F j.val (cell u t j.val)) :=
  (c.clerk j q).star _ _ (r.restrict (c.whole.contained (c.layout.leader _ q)))

theorem span (r : Matches u t L f σ) (A : Form F (Fin n → F)) :
    blends F (virtuals (ports part f A)) (part.active L) = Submodule.span F (tightSet P) := by
  have e := join_span (fun j : part.Tops => forget (Θ j.val)) (part.active L)
  rw [c.glued.joined] at e
  rw [e]
  apply swap_parts
  intro i l
  rw [leaves_set,c.layout.strand]
  exact (c.star r i l).span.symm

theorem search (r : Matches u t L f σ) (o : ∀ i, σ i % 2 = 1)
    (g : ValidAt L P f σ)
    {l : ℤ} {v : Fin n → F} (pos : 0 < l) (allow : Allowed f σ a v)
    (legal : Legal f σ A)
    (real : Realizes (stretch f a l) σ (installed P f A a v) (stars F a L))
    {w b : ℤ} {z : Fin n → F} (q : Query f σ a L w b z) :
    ∃ T, Wedge.confined (ports part f A) (part.active L) T ∧
      ((ports part f A).inputRow (atPrice f a v)).success z T := by
  apply from_span _ q
  rw [c.span r A]
  exact earlier_span o legal allow pos g.sound installed_raw real

theorem agree (w : part.Tops) (q : w ∈ part.active L) :
    {i | (ports part f A).ofAxis i = w} ⊆ L :=
  (c.layout.strand _).symm ▸ c.whole.contained (c.layout.leader _ q)

omit c in
theorem disjoint (i j : part.Tops) (r : i ≠ j) :
    Disjoint (cell u t i.val) (cell u t j.val) :=
  Set.disjoint_left.mpr fun _ a b => r (Subtype.ext (Fin.ext (Eq.trans (Eq.symm a) b)))

end Context
end NR53.Recovery.Mid.Fir

