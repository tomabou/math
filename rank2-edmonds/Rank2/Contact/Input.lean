import Rank2.Internal.SeatPacket
import Rank2.Contact.Recover

/-! Assemble the two direction tables, preserving every other field
of the working state. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

namespace Round
open Code Internal
variable {z : Fin d → K} {D₂ : Forest.EntryTable m 2 K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y : Lens.Banks m K}
  {E E' : Finset (Line m)} {f f' : Jobs m}

variable {a₀ : Gear d m k} {ρ : Rates} {C₀ : Cover m} 

variable [DecidableEq K] {t t' : Trail m} {c₁ c₂ : Cause m}

open Large Large.Flow


def combine (d m : ℕ) (p : Code (State d m) (Point m)) : Code (State d m) (Sweep.Base m) :=
  .pair (core d m) (.pair p (weights d m))

variable {r₁ r₂ : Code (State d m) (Point m)}

theorem combine_ok (hp : Meets (r₁.run (height g) (state z B D₂ l R Y)) x w h) :
    Meets ((combine d m r₁).run (height g) (state z B D₂ l R Y)) (B,x,l.flat.wt) w h := by
  have h₁ : Meets ((core d m).run (height g) (state z B D₂ l R Y)) B 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((weights d m).run (height g) (state z B D₂ l R Y)) l.flat.wt 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (pair_meets h₁ (pair_meets hp h₂)).weaken (by omega) (by omega)

def input (r₁ r₂ : Code (State d m) (Point m)) : Code (State d m) (Sweep.Board m) :=
  .pair (raw d m) (.pair (combine d m r₁) (combine d m r₂))

theorem input_ok (hp : Meets (r₁.run (height g) (state z B D₂ l R Y)) x w h)
    (hq : Meets (r₂.run (height g) (state z B D₂ l R Y)) y w h) :
    Meets ((input r₁ r₂).run (height g) (state z B D₂ l R Y))
      (Sweep.board l B x y l.flat.wt) (2*w) h := by
  have hr : Meets ((raw d m).run (height g) (state z B D₂ l R Y)) l.raw 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (pair_meets hr (pair_meets (combine_ok hp) (combine_ok hq))).weaken (by omega) (by omega)

def masks (C : Route m) (e r : T) {W : Wire} :
    Flow W W ((T → Bool) × (T → Bool)) :=
  (Lens.Mask.full C e).bind fun θ => (Lens.Mask.full C r).map fun φ => (θ,φ)

theorem masks_ok {W : Wire} (g : Gauge K) (x : W K) (C : Route m) (e r : T) :
    Holds (masks C e r) (height g) x x (Lens.rule C e,Lens.rule C r) (36*m) 0 :=
  ((Lens.Mask.full_ok g x C e).bind
    (f:=fun θ => (Lens.Mask.full C r).map fun φ => (θ,φ))
    ((Lens.Mask.full_ok g x C r).map _)).weaken (by omega) le_rfl

def join (a : Gear d m k) (u : Cover m) (i j i₀ : Fin m) (c₁ c₂ : Cause m) :
    Flow (State d m) (State d m) T :=
  (masks u.route (i,c₁.axis) (j,c₂.axis)).bind fun p =>
    (Sweep.collide u c₁.before c₂.before p.1 p.2 k i₀).withData
      (input (recover a u.route i i₀ c₁) (recover a u.route j i₀ c₂)) (fun _ => .fst)

theorem carry {a : Gear d m k} {u : Cover m} {x : State d m K}
    (hp : Holds ((Sweep.collide u c₁.before c₂.before (Lens.rule u.route (i,c₁.axis))
      (Lens.rule u.route (j,c₂.axis)) k i₀).withData
        (input (recover a u.route i i₀ c₁) (recover a u.route j i₀ c₂)) (fun _ => .fst))
      (height g) x x e w h) :
    Holds (join a u i j i₀ c₁ c₂) (height g) x x e (36*m+w) (max 0 h) := by
  have hm := masks_ok (W:=State d m) g x u.route (i,c₁.axis) (j,c₂.axis)
  unfold join
  exact hm.bind hp

def calculateW (m k : ℕ) (ρ : Rates) :=
  36*m+(2*Lens.pointW m (k^2) ρ.small + Sweep.collideW m k)

def joinW (m k : ℕ) (ρ : Rates) :=
  calculateW m k ρ + Layout.Seat.gatherW (packet k)

end Round
end Rank2.Local
