import NR15.Tier.QsAdvance
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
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
variable [DecidableEq F] {h : Kit n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
variable {l : ℤ} {root : Fin n → Fin n} {hv : v a = 1}

variable {α β : Upper (Fin n)} {ρ : Fin n → Fin n} {r : Bool}
  {base : Rescan.Period.Partition n}

open NR15.Tier.Track
variable {m : ℕ} {a₀ b₀ : Structure (Fin n)}

namespace Active


set_option maxHeartbeats 1600000 in
theorem real [NeZero n] (h : Kit n u) (start : Layout u 0 base)
    (e : Spin.Routed (orderTag n u.1.2)
      (recall base.pin u.1.2 (color u) u.2.2.2.2) r t a₀ π f σ P A₀)
    (labels : a₀.Pairs (Refill.localName base.pin)) (fit : a₀.EvenFees π)
    (q : Layout u t part) (m : Away u 0 t a₀.zone)
    (y : Matches u 0 a₀.zone π σ) (o : ∀ i, σ i % 2 = 1) (bound : t+a₀.nodes ≤ u.1.2.1) :
    Active h t (t+a₀.nodes) a₀ f σ P A₀ := by
  induction e generalizing part with
  | void => exact Active.void h q bound
  | @pair t i j π f σ ne v odd =>
    have b : Upper.Build (F:=F) r (.real (.pair j i)) id π f σ
        (leaf F f σ j {j,i}) (LinearEquiv.refl _ _) := .real (.pair ne v odd)
    exact terminal (River.terminal h q start b m (by exact Or.inl rfl) (River.real_area labels)
      (fun _ p _ d => ⟨p,d⟩) y v odd) bound
  | @merge t α β π f σ P R A B a b z ih jh =>
    rw [Structure.nodes,← Nat.add_assoc] at bound
    have l := ih labels.1 fit.1 q (m.shrink Set.subset_union_left)
      (y.restrict Set.subset_union_left) o (by omega)
    obtain ⟨w,s⟩ := l.layout
    have k := jh labels.2 fit.2 s ((m.shrink Set.subset_union_right).trans
      (Away.of_span (Nat.le_add_right _ _) a.kept.taped.span z))
      (y.restrict Set.subset_union_right) o bound
    rw [Structure.nodes,←Nat.add_assoc]
    refine l.merge k z a.kept.taped.built.confined b.kept.taped.built.confined ?_
    intro Δ w d x y w' d' x' y' u v ch
    exact Chose.fork ch a.kept.taped.built b.kept.taped.built z u v
  | @raise t α π f σ P B l j v hv A a pos held allow legal off cross small range all entry data ih =>
    have b : Upper.Build r (.real α) id π f σ P B := .real a.kept.taped.built
    have e := ih labels fit q m y o (by rw [Structure.nodes] at bound;omega)
    rw [Structure.nodes,←Nat.add_assoc]
    exact Active.lift e start b fit y o pos held allow legal off cross small range all entry data
  | adjust old z g ih =>
    have b := ih labels (Structure.EvenFees.congr fit (fun _ v => (g _ v).1.symm))
      q m (River.restrict y (fun _ d => ⟨(g _ d).1,(g _ d).2.2⟩)) z bound
    exact b.adjust old.kept.taped.built.good (fun _ d => (g _ d).2)


set_option maxHeartbeats 1600000 in
theorem upper [NeZero n] (h : Kit n u) (start : Layout u 0 base)
    (e : Upper.Routed (orderTag n u.1.2)
      (recall base.pin u.1.2 (color u) u.2.2.2.2) r t α ρ π f σ P A₀)
    (labels : Refill.Labels base.pin ρ α) (fit : α.FitsLeaves π σ)
    (q : Layout u t part) (m : Away u 0 t α.zone)
    (y : Matches u 0 α.zone π σ) (o : ∀ i, σ i % 2 = 1) (bound : t+α.nodes ≤ u.1.2.1) :
    Active h t (t+α.nodes) α.full f σ P A₀ := by
  induction e generalizing part with
  | real a => exact Active.real h start a labels fit q m y o bound
  | @cut t α ρ π f σ l j pos pin names v odd =>
    have b : Upper.Build (F:=F) r (.cut l α) ρ π f σ
        (leaf F f σ j α.zone) (LinearEquiv.refl _ _) := .cut pos pin names v odd
    exact terminal (River.terminal h q start b m pin (River.cut_area (α₀:=α) (b₀:=l) labels pin (names _ pin))
      (fun _ p _ d => ⟨p,d⟩) y v odd) bound
  | @merge t α β ρ π f σ P R A B a b z ih jh =>
    rw [Upper.nodes,← Nat.add_assoc] at bound
    have l := ih labels.1 fit.1 q (m.shrink Set.subset_union_left)
      (y.restrict Set.subset_union_left) o (by omega)
    obtain ⟨w,s⟩ := l.layout
    have k := jh labels.2 fit.2 s ((m.shrink Set.subset_union_right).trans
      (Away.of_span (Nat.le_add_right _ _) a.kept.taped.span z))
      (y.restrict Set.subset_union_right) o bound
    rw [Upper.nodes,←Nat.add_assoc]
    refine l.merge k z a.kept.taped.built.confined b.kept.taped.built.confined ?_
    intro Δ w d x y w' d' x' y' u v ch
    exact Upper.fork_chose ch a.kept.taped.built b.kept.taped.built z u v
  | @raise t α ρ π f σ P B l j v hv A a pos held allow legal off cross small range all entry data ih =>
    have e := ih labels fit q m y o (by rw [Upper.nodes] at bound;omega)
    rw [Upper.nodes,←Nat.add_assoc]
    exact Active.lift e start a.kept.taped.built fit y o pos held allow legal off cross small range
      all entry data
  | adjust old z g ih =>
    have b := ih (labels.congr (fun _ y => (g _ y).2.2.2.symm))
      (fit.congr (fun _ v => ⟨(g _ v).1.symm,(g _ v).2.2.1.symm⟩)) q m
      (River.restrict y (fun _ d => ⟨(g _ d).1,(g _ d).2.2.1⟩)) z bound
    exact b.adjust old.kept.taped.built.good (fun _ d => ⟨(g _ d).2.1,(g _ d).2.2.1⟩)


end Active
end NR53.Recovery.Mid.Fir.Fast

