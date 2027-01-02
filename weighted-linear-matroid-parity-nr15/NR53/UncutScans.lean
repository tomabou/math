import NR53.UncutScenes
import NR53.VisitBudget

/-! All prefixes use the replies of this same clock and the actual frame at the corresponding cut. The sole ordering hypothesis stronger than Ordered is the initial priority condition. -/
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
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}

structure Entry (n : ℕ) (z : Cabinet F) (base : Mem ℕ) : Prop where
  positive : 0 < leftTime z
  depth : ∀ i : Fin n, TrueDepth (piles n z i)
  priority : Numbering n base ∧ ∀ pivot, Begin n z base pivot (leftTime z)

def scanBill (a : Track F) (g : Device F) :=
  (a.capacity+1)*scanUnits a.wide g.rate (eventBudget a.wide a.start a.high a.cols a.stops)

theorem scans (x : Exposed a₃) (e : Relay.Performs p₁ c₀) (b : Entry a₃.wide a₃.start a₃.ranking)
    (g : Device F) :
    (∀ i ≤ a₃.stops, Denotes (hopBack^[i] a₃.start) a₃.wide
        (g.runAll.run (a₃.film p₁,i)).1) ∧
    (g.runAll.run (a₃.film p₁,a₃.stops)).2 ≤ a₃.scanBill g := by
  obtain ⟨U,H,u,D,R,P,y⟩ := x.base
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  obtain ⟨w⟩ := y.inspect b.positive
  obtain ⟨l,d⟩ := starts x e
  have h := w.aligned_mono (w.begin_steps b.priority.1 (b.priority.2 false)
    (b.priority.2 true)) (w.dated_length d)
  have f : Formed a₃.wide (a₃.film p₁) := ⟨rfl,rfl⟩
  constructor
  · intro i r
    rw [← ends_on x r]
    exact w.show_prefix g f l d h i (by rwa [rec_len])
  obtain ⟨j,v,_,c⟩ := w.playback g f l d h
  unfold scanBill
  rw [← rec_len (a₃:=a₃) (p₁:=p₁) (i₀:=0) (k₀:=a₃.stops)]
  refine c.trans (spent_events g _ _ _ _ a₃.high a₃.cols a₃.start ?_)
  have r := (w.visits_total x.order v).trans (units_mono _ _ (Nat.add_le_add_right
    (Nat.add_le_add le_rfl (x.toSound.total e)) _))
  exact (Nat.add_le_add r (w.side_events g.g x.order a₃.high a₃.cols _)).trans_eq
    (add_mul _ _ _).symm

end Track

end Timeline

end Uncut

end NR53.Phys
