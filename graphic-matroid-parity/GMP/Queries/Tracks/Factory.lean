import GMP.Queries.Tracks.Credit

/-!
# A single compiled program for the short regime
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
variable {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

abbrev StoreOf (E : Type) := Ranks.Console (Memory E)
abbrev System (E : Type) := Posts.System Badge (StoreOf E)

def width (n : ℕ) := Schedule.width Bounds.exponent (Time.width n)
def span (n : ℕ) := Bounds.bits (Time.width n)
def dates (n ℓ : ℕ) := n/ℓ+1
def board (n m ℓ : ℕ) := Bounds.t n m ℓ (dates n ℓ)

variable {ℓ : ℕ}

def protocol (p : Source E) (G : Instance (Fin n) (Fin m)) (ℓ : ℕ) (e : Sides) :=
  log p G (board n m ℓ) (Bounds.length n m) (width n) e

def Complete (p : Source E) (a : System E) (G : Instance (Fin n) (Fin m))
    (ℓ : ℕ) (e : Sides) :=
  Bounds.Complete a (protocol p G ℓ e) n m ℓ (dates n ℓ) .short

structure Engine (p : Source E) where
  sys : System E
  correct : ∀ {n m ℓ} (G : Instance (Fin n) (Fin m)) (e : Sides),
    Bounds.Input n m ℓ (dates n ℓ) → Nonempty (Complete p sys G ℓ e)

def blank : Badge := (0,0,(0,0),0,0)

theorem build (p : Source E) : Nonempty (Engine p) := by
  obtain ⟨sys,ok⟩ := Ranks.one (v := .short) blank badge_scalar (.inl rfl) (port p)
  exact ⟨sys,fun G e h => ok (picture e _) Ledger.time h⟩

theorem reach (h : Bounds.Input n m ℓ (dates n ℓ)) :
    Bounds.length n m ≤ 2^width n ∧ (board n m ℓ).C ≤ 2^width n :=
  ⟨h.fits.params.span,h.fits.params.channels⟩

def wall (ℓ : ℕ) := capacity ℓ

theorem few {k : ℕ} (a : k ≤ 32*ℓ) :
    2*k ≤ (board n m ℓ).D .short ∧ 2*k+1 ≤ wall ℓ := by
  change 2*k ≤ 64*ℓ ∧ 2*k+1 ≤ 64*ℓ+1
  omega

theorem fits_all (h : Bounds.Input n m ℓ (dates n ℓ)) (lt : i ≤ n+1) :
    i*wall ℓ ≤ 2^span n :=
  (Nat.mul_le_mul_right _ lt).trans (capacity_le h.vertices
    (h.short.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))

theorem within_calendar (h : i < dates n ℓ) : i < (board n m ℓ).T := by
  exact h.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)

end GMP.Queries.Tracks
