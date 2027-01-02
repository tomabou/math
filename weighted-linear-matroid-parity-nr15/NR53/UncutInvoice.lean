import NR53.UncutSignals

/-! The sum of clock fees is bounded using the actual number of issued changes and the total stock of keys. The same proof bounds the total size of all reported tie lists. -/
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

def bill (a : Track F) (p : Relay.Scan F) (i : ℕ) :=
  Relay.fee p (Relay.job p (initial a.start) (signals a.start) a.snapshots i) a.capacity

def clockFee (c m n s t : ℕ) :=
  (c+1)*(2*n*t+1728*(m*n))*(12*s*logFactor n)

namespace Sound
variable (d₃ : a₃.Sound)
include d₃

theorem many : a₃.calls ≤ 2*a₃.cols*a₃.stops := by
  have r : period a₃.start = a₃.top+1+a₃.start.1.1.1.1.1.1+1 := rfl
  have x := d₃.fit.sub
  have y := d₃.fit.cols
  rw [d₃.axes] at r
  exact Nat.mul_le_mul_right _ (by omega)

theorem listing (e : Relay.Performs p₁ c₀) :
    Relay.listings p₁ (initial a₃.start) (signals a₃.start) a₃.snapshots a₃.calls ≤
      1728*(a₃.high*a₃.cols) := by
  obtain ⟨U,H,v,D,R,P,y⟩ := d₃.base
  exact ((d₃.script.traced size).listings d₃.clocks size y d₃.order e).trans
    ((Nat.mul_le_mul_left _ d₃.geometry.area).trans_eq (by ring))

theorem invoice (e : Relay.Performs p₁ c₀) :
    ∑ j ∈ range a₃.calls, a₃.bill p₁ j ≤
      (clockFee c₀ a₃.high a₃.cols a₃.window a₃.stops:ℝ) := by
  obtain ⟨U,H,v,D,R,P,y⟩ := d₃.base
  have q := (d₃.script.traced size).invoice (c:=c₀) d₃.clocks size y d₃.order
  refine (d₃.clocks.bound e).trans (Nat.cast_le.mpr (q.trans ?_))
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add d₃.many ?_))
    (d₃.geometry.tariff (z:=1) d₃.fit.live)
  exact (Nat.mul_le_mul_left _ d₃.geometry.area).trans_eq (by ring)

end Sound

end Track

end Timeline

end Uncut

end NR53.Phys
