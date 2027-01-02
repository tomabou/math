import NR15.Tier.GoLift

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
variable [DecidableEq F] {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
variable {l : ℤ} {root : Fin n → Fin n} {hv : v a = 1}

variable {α β : Upper (Fin n)} {ρ : Fin n → Fin n} {r : Bool}
  {base : Rescan.Period.Partition n}
namespace Flow

variable {a₀ b₀ : Structure (Fin n)}

theorem real_area (h : Refill.localName base.pin a b) :
    base.area a = ({a,b} : Set (Fin n)) := by
  ext k
  refine ⟨fun r => h.2.2 _ r,?_⟩
  rintro (rfl|rfl)
  · exact h.1
  · exact h.2.1

theorem restrict {σ' : Fin n → ℤ} (q : Matches u t L f σ)
    (e : ∀ i ∈ L, π i = f i ∧ σ' i = σ i) : Matches u t L π σ' :=
  fun i a => ⟨(q i a).1.trans (e i a).1.symm,(q i a).2.trans (e i a).2.symm⟩

variable (h : Plan n u) (start : Layout u 0 base)
include h start

set_option maxHeartbeats 1600000 in
theorem real [NeZero n]
    (e : Spin.Routed (orderTag n u.1.2)
      (recall base.pin u.1.2 (color u) u.2.2.2.2) r t a₀ π f σ P A₀)
    (labels : a₀.Pairs (Refill.localName base.pin)) (fit : a₀.EvenFees π)
    (q : Layout u t part) (m : Away u 0 t a₀.zone)
    (y : Matches u 0 a₀.zone π σ) (o : ∀ i, σ i % 2 = 1) :
    Flow h (t+a₀.nodes) a₀ f σ P A₀ := by
  induction e generalizing part with
  | void => exact Flow.void q h
  | @pair t i j π f σ ne v odd =>
    have b : Upper.Build (F:=F) r (.real (.pair j i)) id π f σ
        (leaf F f σ j {j,i}) (LinearEquiv.refl _ _) := .real (.pair ne v odd)
    exact terminal h q start b m (by exact Or.inl rfl) (real_area labels)
      (fun _ p _ d => ⟨p,d⟩) y v odd
  | @merge t α β π f σ P R A B a b z ih jh =>
    have l := ih labels.1 fit.1 q (m.shrink Set.subset_union_left)
      (y.restrict Set.subset_union_left) o
    obtain ⟨w,s⟩ := l.packed.layout
    have k := jh labels.2 fit.2 s ((m.shrink Set.subset_union_right).trans
      (Away.of_span (Nat.le_add_right _ _) a.kept.taped.span z))
      (y.restrict Set.subset_union_right) o
    rw [Structure.nodes,←Nat.add_assoc]
    exact l.merge k (Away.of_span (Nat.le_add_right _ _) b.kept.taped.span z.symm) z
      a.kept.taped.built.confined b.kept.taped.built.confined
  | @raise t α π f σ P B l j v hv A a pos held allow legal off cross small range all entry data ih =>
    have b : Upper.Build r (.real α) id π f σ P B := .real a.kept.taped.built
    have e := ih labels fit q m y o
    rw [Structure.nodes,←Nat.add_assoc]
    exact Flow.lift e start b fit y o pos held allow legal off cross small range all entry data
  | adjust _ z g ih =>
    have b := ih labels (Structure.EvenFees.congr fit (fun _ v => (g _ v).1.symm))
      q m (restrict y (fun _ d => ⟨(g _ d).1,(g _ d).2.2⟩)) z
    exact b.adjust (fun _ d => (g _ d).2)

end Flow
end NR53.Recovery.Mid.Fir

