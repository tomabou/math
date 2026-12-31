import Rank2.Internal.SeatApply
import Rank2.Minimum.Pay
import Rank2.Dead.Refresh
/-! Immutable input of a pass, its two mutable indices and the
three small numerical routines used to consult them. -/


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


def pad (q : ℕ) (S : Area m) : Layout m q :=
  Layout.Seat.fill (Layout.empty m q) S

theorem area_pad (hq : S.card ≤ q) : (pad q S).area = S := by
  have he : ((Layout.empty m q).area ∪ S).card ≤ q := by simpa using hq
  simpa only [pad,Layout.empty_area,Finset.empty_union] using (Layout.Seat.fill_ok he).2

structure Gear (d m k : ℕ) where
  read : Square.Routine d (k^2) 1
  solve : Reach.Tools d (k^2)
  label : Fast.Labels d (2*m)

structure Rates where
  amount : ℝ
  small : ℕ
  sort : ℕ
  h : ℕ
  t : ℕ
  peak : ℕ

structure Licensed (a : Gear d m k) (r : Rates) : Prop where
  read : ∃ P, Square.Certified a.read r.amount (1/2) P ∧ Lens.Fits P d (k^2) r.h r.t
  solve : ∃ G P Q, Reach.Fits a.solve r.small G P Q ∧
    Lens.pointH P Q d (k^2) G r.h ≤ r.peak
  label : ∃ L, Fast.LabelsOK a.label r.sort L ∧ Keys.bump L (2*m) r.t ≤ r.peak
  height : Lens.colH r.h ≤ r.t
  scan : Keys.Tree.checkH r.t ≤ r.peak
  clash : Sweep.collideH m k r.h ≤ r.peak

abbrev Fixed (d m : ℕ) :=
  Both (Both (Point d) (Both (Mat (Line m) (Line m)) (Mat (Line m) (Fin 2))))
    (Both (File m) (Keys.Dict (2*m)))

abbrev State (d m : ℕ) := Both (Fixed d m) (Lens.Banks m)

def fixed (z : Fin d → K) (B : Mid m K) (D : Forest.EntryTable m 2 K)
    (l : Log m K) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) : Fixed d m K :=
  ((z,B,D),l.file,R)

def state (z : Fin d → K) (B : Mid m K) (D : Forest.EntryTable m 2 K)
    (l : Log m K) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) (Y : Lens.Banks m K) : State d m K :=
  (fixed z B D l R,Y)

structure SetUp (g : Gauge K) (r : Rates) (z : Fin d → K) (B : Mid m K)
    (D : Forest.EntryTable m 2 K) (l : Log m K) : Prop where
  two : 2 ≤ r.h
  alphabet : Stage.Alphabet g r.h z
  core : Small g r.h B
  right : Small g r.h D
  clean : Clean g r.h B D l
  wt : ∀ i, height g (l.flat.wt i) ≤ r.h

variable {a₀ : Gear d m k} {ρ : Rates}

theorem Licensed.pos (hc : Licensed a₀ ρ) : 0 < ρ.amount := hc.read.choose_spec.1.1

theorem Licensed.lower (hc : Licensed a₀ ρ) : ρ.h ≤ ρ.t := by
  have := hc.height;unfold Lens.colH at this;omega

theorem Licensed.max (hc : Licensed a₀ ρ) : ρ.h ≤ ρ.peak := by
  have := hc.scan;have := hc.lower;unfold Keys.Tree.checkH at *;omega

theorem SetUp.raise (hs : SetUp g ρ z B D₂ l) (hc : Licensed a₀ ρ) :
    Stage.Alphabet g ρ.t z := ⟨hs.alphabet.1,fun i => (hs.alphabet.2 i).trans hc.lower⟩

end Round
end Rank2.Local
