import FastLDMI.Repair.Optimum

/-! # Interface for the bottom-up and top-down passes of a rebuild -/
open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Arbor
open Polar
noncomputable section
variable {V K U W : Type} [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [Fintype W] [DecidableEq W] {P Q : Input V K} {C : V → Prop}
  {e : U → V} {f : W → V} {q r : V → ℤ} {L M : Matrix V V K} {D : Finset V}
  {X Y : Prop} {h : V}

/-- Data known at all layers, without a regularity hypothesis on the
restriction of the pivot to a subtree. -/
structure Switch (P Q : Input V K) (D : Finset V) : Prop where
  old : Alt P.mat
  new : Alt Q.mat
  mate : Q.mate = P.mate
  paired : ∀ i, P.mate i ∈ D ↔ i ∈ D
  pay : ∀ i, P.mate i ≠ i → Q.pay i = flipPrice P.pay D i

/-- The last argument is the assertion recovered in the downward pass.
It can involve *all* enumerations even though the upward step and its
comparison are on a single enumeration. -/
structure Stamp (P Q : Input V K) (C : V → Prop) (D : Finset V) (q r : V → ℤ)
    (L M : Matrix V V K) (X : Prop) : Prop where
  parity : ∀ i, C i → r i % 2 = q i % 2
  unit : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → IsUnit (M.submatrix e e).det
  step : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → (P.reserve e q L).Attains (partOf e D) →
    ∃ R, Table.Up (P.reserve e q L) (Q.reserve e r M) (partOf e D) R X

theorem Stamp.map (a : Stamp P Q C D q r L M X) (w : X → Y) :
    Stamp P Q C D q r L M Y := by
  refine ⟨a.parity,a.unit,?_⟩
  intro U _ _ e s t
  obtain ⟨R,u⟩ := a.step s t
  exact ⟨R,u.map w⟩

theorem canonical {R : Polar.Change U K} (u : (P.reserve e q L).Safe)
    (y : Table.Up (P.reserve e q L) (Q.reserve e r M) (partOf e D) R X) :
    R = contrast P Q e L M D := y.rel.eq_compare u.iso

theorem discharge {R : Polar.Change U K} {S : Polar.Change W K}
    (a : Span C e) (b : Span C f)
    (u : (P.reserve e q L).Safe) (v : (P.reserve f q L).Safe)
    (y : Table.Up (P.reserve e q L) (Q.reserve e r M) (partOf e D) R X)
    (z : Table.Up (P.reserve f q L) (Q.reserve f r M) (partOf f D) S Y)
    (p : Preserves (r ∘ f) (q ∘ f) S) : X := by
  apply y.finish
  refine ⟨y.approx.iso,?_⟩
  change Respects (price (r ∘ e)) (price (q ∘ e)) R
  rw [canonical u y]
  apply filtered_reindex a b
  rw [← canonical v z]; exact p.filtered

omit [DecidableEq V] in
theorem skew_sub {A : Matrix V V K} (a : Alt A) (e : U → V) : Alt (A.submatrix e e) :=
  ⟨fun _ => a.diag _,fun _ _ => a.skew ..⟩

omit [DecidableEq V] in
theorem unit_sub {N : Matrix V V K} (a : Span C e) (b : Span C f)
    (u : IsUnit (N.submatrix f f).det) : IsUnit (N.submatrix e e).det := by
  obtain ⟨p,g⟩ := a.equiv b
  have h := det_submatrix_equiv_self p (N.submatrix f f)
  rw [submatrix_submatrix,show f ∘ p = e from funext g] at h
  exact h.symm ▸ u

theorem Stamp.point (a : Switch P Q D) (g : OrdinaryPoint P C h L) (m : M h h = 1)
    (t : r h = flipPrice q D h) :
    Stamp P Q C D q r L M (Real Q C h r M .point) := by
  have y : OrdinaryPoint Q C h M := ⟨g.singleton,a.mate.symm ▸ g.fixed,m⟩
  refine ⟨fun i p => ?_,(y.face a.new r).unit,?_⟩
  · rw [(g.singleton i).mp p,t,flipPrice]; split <;> omega
  intro U _ _ e s _
  have eq : r ∘ e = flipPrice (q ∘ e) (partOf e D) := by
    rw [← partOf_flip]; ext; simp only [Function.comp_apply,g.val s,t]
  rw [g.reserve s a.old,y.reserve s a.new,eq]
  exact ⟨_,(Table.optional_up K _ _).map fun _ => .point y⟩

end
end FastLDMI.Arbor
