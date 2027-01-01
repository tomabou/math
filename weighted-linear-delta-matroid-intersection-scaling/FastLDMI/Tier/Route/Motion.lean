import FastLDMI.Tier.Route.Partition
import FastLDMI.Tier.Sectional.Confined
import FastLDMI.Frontier.Parity

/-! # Every emitted event acts by a local isometry preserving parity -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {h i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}

variable {z : Track policy F}

open Sectional
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}


structure Rotates (A : Polar.Change (Fin m) K) : Prop extends Iso A where
  parity : ∀ {R}, Plane R → Polar.Even R → Polar.Even (A*R)

theorem Rotates.one : Rotates (1 : Polar.Change (Fin m) K) :=
  ⟨Iso.one,fun _ h => by rw [Matrix.one_mul]; exact h⟩

theorem Rotates.mul (g : Rotates A₁) (h : Rotates A₂) : Rotates (A₁ * A₂) :=
  ⟨g.toIso.mul h.toIso,fun p e => by
    rw [Matrix.mul_assoc]
    exact g.parity (h.toIso.map p) (h.parity p e)⟩

theorem counted (a : Preserves (fun _ => 1) (fun _ => 1) A) : Rotates A :=
  ⟨a.toIso,fun h b => a.even h b⟩

theorem packet_rotate {B : Packet (Fin m) K} {l : Fin m → ℤ}
    (g : B.Valid l) : Rotates B.change := by
  refine ⟨g.preserves.toIso,?_⟩
  intro P h u
  rw [Packet.change,Matrix.mul_assoc,Matrix.mul_assoc]
  exact pair_parity _ _ ((slide_count g.alt).mul (basis_count g.basis.unit)) h u

omit [Fintype V] in
theorem packet_valid (e : V ≃ Fin m) (g : Good s) (v : Batch.Frame V K) (t : s.frame = some v) :
    (Trial.packet e s v).Valid ((v.collect s.item.hub).low.q ∘ e.symm) := by
  obtain ⟨_,_,_,_,_,h⟩ := g.receipt _ t
  exact Tier.Emit.certificate h _

omit [Fintype V] in
theorem confined_primary (g : Good s) (a : Trial.Local C s e) :
    Trial.Confined (lift C) (primary e s) := by
  unfold primary
  cases t : s.frame with
  | none => exact confined_one _
  | some v =>
    have h := packet_valid e g _ t
    change Trial.Confined _ (Trial.packet e s v).change
    apply confined_mul
    · apply confined_mul
      · apply confined_turn
        simpa using (show C (Trial.packet e s v).hub from a.hub)
      exact confined_mul (confined_slide (a.storage v))
        (confined_basis (a.mixing v) h.basis.unit)
    apply confined_turn
    simpa using a.origin _ t

omit [Fintype V] in
theorem confined_motion (g : Good s) (a : Trial.Local C s e) :
    Trial.Confined (lift C) (motion e s) :=
  confined_mul (confined_primary g a)
    (confined_mul (confined_basis a.linear (linear_unit e g)) (confined_slide a.skew))

omit [Fintype V] in
theorem motion_rotate (e : V ≃ Fin m) (g : Good s) :
    Rotates (motion e s) := by
  apply Rotates.mul
  · unfold primary
    cases t : s.frame with
    | none => exact Rotates.one
    | some v => exact packet_rotate (packet_valid e g _ t)
  exact counted ((basis_count (linear_unit e g)).mul (slide_count (contact_alt g e)))


end
end FastLDMI.Tier.Route
