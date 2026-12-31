import NR53.HistoryAdvance

/-! The last sample of each finished part has exactly the current physical support. The class key and mode do not enter the code. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery Recovery.Book Wedge Wedge.Recover
open scoped Classical
open Sample
variable {n p : ℕ} {M : Finset (Fin n)} {E : Finset (Sample (Fin n))}
variable {F : Type} [Field F] [DecidableEq F] {q : Model M E} {c : Key M E}
  {pin : Fin n} {T P : Tagged F (Fin n) (Fin p)} {X L : Set (Fin n)}
  {π ρ τ : Fin n → ℤ} {B D₀ : Recovery.Book F} {W V : Set ℕ} {s : ℕ}
open Skew Skew.Hubs
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {γ : Fin n → Bool} {k j : H} {i : Fin n}
  {Q : H → Tagged F (Fin n) (Fin p)} {a : H → Slot} {Y : H → Finset (Sample (Fin n))}

namespace Entries
variable (h : Entries q R S γ Q π τ Y a B W)

def Closed :=
  ∀ j, ∀ v : j ∈ S, ∀ d : point R γ j ∈ Y j, 
    q.high (key M ((h.valid j v).inside.sub d)) = point R γ j

variable {h}

theorem Closed.layout (f : h.Closed) :
    Grove.Complete R S (routeKey q R γ Y) q.B := by
  intro j v c e i
  obtain ⟨d,rfl⟩ := (h.valid j v).found e
  rw [Ends.B,f j v d]
  exact point_mem

theorem Closed.valid (f : h.Closed) (lim : n ≤ 4 * (massOf M+p+1))
    (v : j ∈ S) :
    Book.available (Q j) (R.hub j) {i | R.ofAxis i = j} π τ (a j).head
      ((arrival q R γ Y j).map q.region) (massOf M) B W := by
  have z := (h.valid _ v).finish lim (f j v)
  rw [point_set] at z
  simpa only [arrival,Grove.classLink,routeKey,Option.map_map,Function.comp_def,Model.node] using z

theorem terminal [Fintype H] (h : Entries q R S γ Q π τ Y a B W) (u : E = gather S Y) :
    h.Closed := by
  subst E
  intro j v d
  exact h.parts.finish v d q.toEnds

end Entries

/-! Conditions at the instant a positive part is formed. A change of color starts a new recovery record. -/
section
variable [Fintype H]

def spanLog (R : Hubs D H) (S : Set H) (γ : Fin n → Bool) (pin : Fin n)
    (Y : H → Finset (Sample (Fin n))) := insert (rangeOf R S γ pin) (gather S Y)

def modeKey (M : Finset (Fin n)) (R : Hubs D H) (γ : Fin n → Bool)
    (S : Set H) (pin : Fin n) (a : H → Slot) (s : ℕ) :=
  ∀ j ∈ S, (R.hub j).val = s ↔ (a j).head.1 = true ∧
    ((rangeOf R S γ pin).1 ∩ M).card < ((point R γ j).1 ∩ M).card*2

structure Formed (q : Model M E) (R : Hubs D H) (S : Set H) (γ : Fin n → Bool)
    (pin : Fin n) (Q : H → Tagged F (Fin n) (Fin p)) (π τ : Fin n → ℤ)
    (Y : H → Finset (Sample (Fin n))) (a : H → Slot) (B : Recovery.Book F) (W : Set ℕ)
    : Prop extends Entries q R S γ Q π τ Y a B W where
  pos : ((rangeOf R S γ pin).1 ∩ M).Nonempty
  mark : ∀ i, γ i = true ↔ i ∈ M
  up : ∀ j ∈ S, point R γ j ∈ Y j → Sample.le M (point R γ j) (rangeOf R S γ pin)
  cell : Inside M E (rangeOf R S γ pin) (spanLog R S γ pin Y)

namespace Formed
variable (f : Formed q R S γ pin Q π τ Y a B W)
def idx := key M (f.cell.sub (mem_insert_self _ _))
def start (_f : Formed q R S γ pin Q π τ Y a B W) := ∀ j ∈ S, point R γ j ∈ Y j → color M (point R γ j) ≠ color M (rangeOf R S γ pin)

include f

theorem past : Past M (rangeOf R S γ pin) (spanLog R S γ pin Y) :=
  f.parts.join f.pos f.up

theorem closed (d : f.start) :
    f.toEntries.Closed :=
  fun _ l r => f.parts.closed q.toEnds f.cell f.up l r (d _ l r)

end Formed

end

end NR53.Packing
