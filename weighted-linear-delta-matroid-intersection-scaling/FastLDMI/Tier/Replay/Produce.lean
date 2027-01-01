import FastLDMI.Tier.Replay.Component
import FastLDMI.Tier.Route.Overlay

/-! # Execution of the pivot and replay on an exposed report -/


open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Replay
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional Route
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}

variable {z : Locus policy F}

open Pulse
variable {N H M₀ a₀ u₀' : ℕ} {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : Kernels}
  {U : Store V K} {O : Bin V K} {w₁ : Report V K r.len}


theorem coordinates (y : Stream.Output r policy U O c p x w₁ a b) :
    ∃ z : Locus policy w₁.events, z.stage 0 = x ∧ z.contact = roots x ∧
      z.stage w₁.tape.length = beginFrom U O := by
  obtain ⟨u,f,g⟩ := Route.restore y
  exact ⟨u.enriched,f,congrArg roots f,g⟩

theorem pull (y : Candidate z r e B X D) :
    Pull (Pending.decode X) (mandatory F k) (rootmap z e B) := by
  rw [y.matrix,Trial.overlay_decode,rootmap,z.entry_eq,← Matrix.mul_assoc]
  exact (result_pull r e y.alt (fun α => (z.step α).good)).contact (z.stored_alt e)

variable [DecidableEq K]

def produce (r : Axis V) (g : Kernels) (pos : 0 < m) (mode : Adapt.Mode) (H : ℕ)
    (e : V ≃ Fin m) (F : Jobs V K k) (x : Traverse.State V K) (D : Finset (Fin m))
    (X : Square K m k) := do
  let G ← augment r e x X
  let q ← ref x.q
  Reform.run g pos mode H e F q D G

def price (B C ε : ℝ) (N l m k H M u a d : ℕ) (mode : Adapt.Mode) :=
  190*(l+m+(k+k)+1)^2 + 1 + (2 + Reform.cost B C ε N m k H M u a d mode)

theorem produce_spec (h : Reform.Conditions g₀ ε S₀ T₀ B₀ C₀ m N H M₀ u₀' a₀)
    (y : Candidate z r e B (Trial.overlay X (z.stored e)) D)
    (u : z.contact = roots (z.stage 0)) (t : Reform.Geometry e F H) (mode : Adapt.Mode) :
    (produce r g₀ h.pos mode H e F (z.stage 0) D X).Ensures
      (fun v => ∃ R, Run z r e B (Trial.overlay X (z.stored e)) D v R)
      (price B₀ C₀ ε N r.len m k H M₀ u₀' a₀ (D.card+(mandatory F k).card) mode) := by
  unfold produce price
  apply after_time (augment_time ..)
  apply after_time (show (ref (z.stage 0).q).time ≤ 1 from le_rfl)
  rw [augment_val,← u,ref_val]
  exact (Reform.run_spec h (pull y) t y.tests y.showAt _ mode).post fun _ w => by
    obtain ⟨R,f,g⟩ := w.rows
    exact ⟨R,y,w.pivot,f,g⟩


end
end FastLDMI.Tier.Replay
