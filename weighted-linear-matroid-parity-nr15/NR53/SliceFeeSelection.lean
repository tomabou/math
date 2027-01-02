import NR53.LaneCurrent
import NR53.UncutThrough
import NR53.UncutExtraCost
import NR53.NeedleTree
import NR53.LaneRoom

/-! Use the actual finite command chain for both the selected-cell certificate and the two response semantics. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Extra
variable {i₄ j₄ k₄ : ℕ} {v₄ : Fin n → F} {f₄ : Grid F}
open Timeline
variable {I : Type*} {a₃ : Track F} {A₃ : I → Track F} {x₅ : I → Cabinet F}
  {L₅ n₅ m₅ r₅ K₅ N₅ s₅ : I → ℕ} {T : I → ℝ} {f₅ : I → RankedGrid F}
open Track.Cruise (roots)
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ} {g₃ : Device F}

def LowInk (z : Cabinet F) (n K : ℕ) := ∀ i : Fin n, Pile.inked (piles n z i) ≤ 16*K

theorem brief_extend_counted {ρ : Mem ℕ} (J : Issuer F) (x : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) (y : Stacked R z P)
    (o : Ordered n z) (b : Track.Entry n z ρ)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) (s : Space z K₀) :
    ∃ k Q, let a := track z n K₀ N₀ s₀ k Q (augment n z f) ρ
           Selected J a ∧ Completed A root z a.reportAtEnd ∧
             Auxiliary n (conclude z) a.unload := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  obtain ⟨Q,l,k,c,h,a,e⟩ := finite_sequence J (Front.walk y) o 0
  have r := h.transfers.1
  rw [h.duration.2] at r
  have v : Timeline.Full J (track z n K₀ N₀ s₀ k Q (augment n z f) ρ) :=
    ⟨expose h x y o q (retained g),b,a,r,e⟩
  obtain ⟨_,u,w,_⟩ := h.sizes x
  rw [h.duration.2] at u w
  have d := h.active_count
  rw [h.duration.2] at d
  exact ⟨k,Q,⟨⟨v,u,w⟩,d⟩,delivered h x y o b q (retained g) v,presented h (attached z n f) s v⟩

theorem brief_completed_counted {ρ : Mem ℕ} (J : Issuer F) (x : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) (y : Stacked R z P)
    (o : Ordered n z) (b : Track.Entry n z ρ)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    ∃ k Q, Selected J (track z n K₀ N₀ s₀ k Q f ρ) ∧
      Completed A root z (track z n K₀ N₀ s₀ k Q f ρ).reportAtEnd := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  obtain ⟨Q,l,k,c,h,a,e⟩ := finite_sequence J (Front.walk y) o 0
  have r := h.transfers.1
  rw [h.duration.2] at r
  have v : Timeline.Full J (track z n K₀ N₀ s₀ k Q f ρ) := ⟨expose h x y o q g,b,a,r,e⟩
  obtain ⟨_,u,w,_⟩ := h.sizes x
  rw [h.duration.2] at u w
  have d := h.active_count
  rw [h.duration.2] at d
  exact ⟨k,Q,⟨⟨v,u,w⟩,d⟩,delivered h x y o b q g v⟩

end Extra
end Uncut

end NR53.Phys
