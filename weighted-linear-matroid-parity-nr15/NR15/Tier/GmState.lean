import NR15.Tier.GePacked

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

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
variable {l : ℤ} {root : Fin n → Fin n} {hv : v a = 1}

variable {α β : Structure (Fin n)} {r : Bool}

/-- Current prices and sectors after executing a postorder prefix. -/
structure Flow (h : Plan n u) (t : ℕ) (α : Structure (Fin n))
    (f σ : Fin n → ℤ) (P : FamilyOut F (Fin n))
    (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)) : Prop where
  packed : Packed h t α.zone P A₀
  aligned : Matches u t α.zone f σ
  closed : Whole u 0 α.zone
  stable : ∀ i ∈ α.zone, ∀ j ∈ α.zone, mark u 0 i = mark u 0 j → mark u t i = mark u t j
  together : ∀ i ∈ α.zone, ∀ j ∈ α.zone, mark u t i = mark u t j → α.together i j

namespace Flow

theorem void (y : Layout u t part) (h : Plan n u) :
    Flow h t .void f σ (neutral F (Fin n)) (LinearEquiv.refl _ _) :=
  ⟨Packed.void y h,fun _ z => z.elim,fun _ z => z.elim,fun _ z => z.elim,fun _ z => z.elim⟩

theorem adjust {σ' : Fin n → ℤ} (s : Flow h t α f σ P A₀)
    (e : ∀ i ∈ α.zone, f i = π i ∧ σ i = σ' i) : Flow h t α π σ' P A₀ :=
  ⟨s.packed,fun i b => ⟨(s.aligned i b).1.trans (e i b).1,(s.aligned i b).2.trans (e i b).2⟩,
    s.closed,s.stable,s.together⟩

theorem merge (s : Flow h t α f σ P A₀) (r : Flow h p β f σ R A₁)
    (m : Away u t p α.zone) (e : Disjoint α.zone β.zone)
    (x : Confined A₀ α.zone) (y : Confined A₁ β.zone) :
    Flow h p (.merge α β) f σ (combine P R) (A₀.trans A₁) := by
  have z := s.packed.after m r.packed.layout
  refine ⟨z.merge r.packed e x y,?_,s.closed.union r.closed,?_,?_⟩
  · rintro i (q|q)
    · exact (s.aligned.after m h) i q
    · exact r.aligned i q
  · rintro i (b|b) j _ a
    · have d := s.closed i b j a
      rw [(m.keep h b).1,(m.keep h d).1]
      exact s.stable _ b _ d a
    · exact r.stable _ b _ (r.closed i b j a) a
  · rintro i (b|b) j _ a
    · have d := z.whole i b j a
      rw [(m.keep h b).1,(m.keep h d).1] at a
      exact Or.inl (s.together _ b _ d a)
    · exact Or.inr (r.together _ b _ (r.packed.whole i b j a) a)

theorem raw (f σ : Fin n → ℤ) (w : a ∈ L) :
    Starred (physical L (LinearEquiv.refl _ _) (leaf F f σ a L)) a L := by
  intro k z ne
  refine ⟨f k + f a,σ k + σ a,basisElt F k * basisElt F a,-1,neg_ne_zero.mpr one_ne_zero,
    Or.inr ⟨k,z,ne,rfl,rfl,rfl,?_⟩,[a,k],by simp [ne.symm],?_,?_,Pick.full.central,?_⟩
  · simp only [blade,zero_smul,zero_add,neg_smul,one_smul,basisElt]
    exact (gen_swap _ _).symm.trans (by simp)
  · intro i e
    rcases List.mem_cons.mp e with rfl|e
    · exact w
    · exact (List.mem_singleton.mp e).symm ▸ z
  · intro i;simp [footprint]
  · simp [term,word,basisElt]

theorem bare (h : Plan n u) (m : Away u 0 t L) (e : a ∈ L) :
    UsesBook h t a L (physical L (LinearEquiv.refl _ _) (leaf F f σ a L)) none := by
  intro s q _ B _
  have y : slot u 0 a = (false,a.val,0) := by
    simp only [slot,run_zero,start,tab_in _ _ (show a.val < u.1.1 by rw [h.width];exact a.isLt)]
  rw [(m.keep h e).2.2,y]
  exact supplies_tip (raw _ _ e)

end Flow
end NR53.Recovery.Mid.Fir

