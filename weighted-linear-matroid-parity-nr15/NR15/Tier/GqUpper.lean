import NR15.Tier.GpReal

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

variable {α β : Upper (Fin n)} {ρ : Fin n → Fin n} {r : Bool}
  {base : Rescan.Period.Partition n}
namespace Flow


theorem cut_area {α₀ : Structure (Fin n)} {b₀ : ℤ} (l : Refill.Labels base.pin ρ (.cut b₀ α₀))
    (d : a ∈ α₀.zone) (e : ρ a = a) : base.area a = α₀.zone := by
  obtain ⟨g,u⟩ := l _ d
  rw [g,e] at u
  exact Set.ext fun i => (u i).symm

set_option maxHeartbeats 1600000 in
theorem upper [NeZero n] (h : Plan n u) (start : Layout u 0 base)
    (e : Upper.Routed (orderTag n u.1.2)
      (recall base.pin u.1.2 (color u) u.2.2.2.2) r t α ρ π f σ P A₀)
    (labels : Refill.Labels base.pin ρ α) (fit : α.FitsLeaves π σ)
    (q : Layout u t part) (m : Away u 0 t α.zone)
    (y : Matches u 0 α.zone π σ) (o : ∀ i, σ i % 2 = 1) :
    Flow h (t+α.nodes) α.full f σ P A₀ := by
  induction e generalizing part with
  | real a => exact Flow.real h start a labels fit q m y o
  | @cut t α ρ π f σ l j pos pin names v odd =>
    have b : Upper.Build (F:=F) r (.cut l α) ρ π f σ
        (leaf F f σ j α.zone) (LinearEquiv.refl _ _) := .cut pos pin names v odd
    exact terminal h q start b m pin (cut_area (α₀:=α) (b₀:=l) labels pin (names _ pin))
      (fun _ p _ d => ⟨p,d⟩) y v odd
  | @merge t α β ρ π f σ P R A B a b z ih jh =>
    have l := ih labels.1 fit.1 q (m.shrink Set.subset_union_left)
      (y.restrict Set.subset_union_left) o
    obtain ⟨w,s⟩ := l.packed.layout
    have k := jh labels.2 fit.2 s ((m.shrink Set.subset_union_right).trans
      (Away.of_span (Nat.le_add_right _ _) a.kept.taped.span z))
      (y.restrict Set.subset_union_right) o
    rw [Upper.nodes,←Nat.add_assoc]
    exact l.merge k (Away.of_span (Nat.le_add_right _ _) b.kept.taped.span z.symm) z
      a.kept.taped.built.confined b.kept.taped.built.confined
  | @raise t α ρ π f σ P B l j v hv A a pos held allow legal off cross small range all entry data ih =>
    have e := ih labels fit q m y o
    rw [Upper.nodes,←Nat.add_assoc]
    exact Flow.lift e start a.kept.taped.built fit y o pos held allow legal off cross small range
      all entry data
  | adjust _ z g ih =>
    have b := ih (labels.congr (fun _ y => (g _ y).2.2.2.symm))
      (fit.congr (fun _ v => ⟨(g _ v).1.symm,(g _ v).2.2.1.symm⟩)) q m
      (restrict y (fun _ d => ⟨(g _ d).1,(g _ d).2.2.1⟩)) z
    exact b.adjust (fun _ d => ⟨(g _ d).2.1,(g _ d).2.2.1⟩)

end Flow
end NR53.Recovery.Mid.Fir

