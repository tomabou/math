import FastLDMI.Window.Tiles.Mixed

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Tiles
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

open Recode Cells
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {v : Axis V} {k n N κ d r : ℕ} {e : Fin k → V} {g : V → Fin k}
  {b : Axis (Fin k)} {a : V ≃ Fin n} {C D : Finset V} {i j : V}
  {P : Arbor.Input V K} {x y z : Store V K}
  {B L : Matrix V V K} {A : Matrix (Fin k) (Fin k) K}
  {c : Session.Capsule (Fin k) K}

variable {h : 0 < k} {M : Buffer k K} {f : V → K} {l : List (Fin k)}

/-! In-place update of a row outside the block. All source values for these
updates have already been gathered in the separate tile buffer. -/

def write (a : V ≃ Fin n) (h : 0 < k) (M : Buffer k K) (e : Fin k → V)
    (i : V) (f : V → K) : List (Fin k) → Result (V → K)
  | [] => ⟨f,steps [.read,.jump,.write]⟩
  | j::l =>
    let y := write a h M e i f l
    let r := read a h M i j
    ⟨Function.update y.value (e j) r,y.cost+
      -- two list reads and a test, index computations, tile lookup and row write
      steps [
      .read,.read,.jump,.read,.read,.read,.mul,.read,.read,.mul,
      .read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,
      .read,.read,.read,.read,.write]⟩

theorem write_cost (a : V ≃ Fin n) (h : 0 < k) (M : Buffer k K) (e : Fin k → V)
    (i : V) (f : V → K) (l : List (Fin k)) :
    (write a h M e i f l).cost = 3+25*l.length := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [write,List.length_cons]
    change (write a h M e i f l).cost+25 = _
    omega

theorem write_here (a : V ≃ Fin n) (h : 0 < k) (M : Buffer k K) (e : Fin k → V)
    (i : V) (f : V → K) (j : Fin k) (inj : Function.Injective e) (p : j ∈ l) :
    (write a h M e i f l).value (e j) = read a h M i j := by
  induction l with
  | nil => simp at p
  | cons r l ih =>
    rw [write]
    dsimp only
    by_cases t : j = r
    · rw [t,Function.update_self]
    rw [Function.update_of_ne (inj.ne t),ih ((List.mem_cons.mp p).resolve_left t)]

theorem write_there (a : V ≃ Fin n) (h : 0 < k) (M : Buffer k K) (e : Fin k → V)
    (i : V) (f : V → K) (p : ∀ r, j ≠ e r) (l : List (Fin k)) :
    (write a h M e i f l).value j = f j := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [write]
    dsimp only
    rw [Function.update_of_ne (p r),ih]

end Tiles

end
end FastLDMI.Gliding
