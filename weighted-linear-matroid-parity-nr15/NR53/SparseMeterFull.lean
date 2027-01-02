import NR53.SparseMeterPlan
import NR53.UncutRecorded
import NR53.UncutLedger

/-! The same finite construction provides both the complete track and the small aggregate transfer counts required for selective execution. -/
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

open Track (heads)

structure Counted (J : Issuer F) (a : Track F) : Prop extends Full J a where
  left : localCount a.tape (a.pos a.stops) true ≤ 2*a.high
  right : localCount a.tape (a.pos a.stops) false ≤ 2*a.cols

variable {a₃ : Track F}

theorem Counted.sample (v : Counted J a₃) (h : 0 ≤ δ) (u : a₃.high ≤ t)
    {L : Finset ℕ} (r : L.card ≤ 8*t*a₃.cols) (q : L ⊆ Finset.range (a₃.pos a₃.stops)) :
    (∑ i ∈ L, a₃.cell δ i) + Held.Online.terminal δ (fetch F) a₃.history 1 ≤
      meterFee δ a₃.high a₃.cols a₃.window t :=
  sampled_plan h v.fit.room v.fit.fit r u v.left v.right (v.mass.trans v.fit.rows) v.valid q

end Timeline
end Uncut

end NR53.Phys
