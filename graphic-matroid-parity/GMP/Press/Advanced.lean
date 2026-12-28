import GMP.Press.Register

/-! # A complete paid update at one level -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {J K : h.Peak}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}


open GMP.Queries.Channels
open GMP.Queries.Anchor (Cuts)
variable {Z : Commit.Positions (Row n m)} {B' : h.Bag} {ℓ ℓ' : Tracks.Ledger G}

open GMP.Queries.Anchor (tokens Within)
open GMP.Queries.Thresholds (Journal)
variable {T T' : h.Itinerary} {lane limit : ℕ} {N : ℕ} {d₀ : Fin (k+1)}
  {j₀ : Fin 2}

variable {a₀ b₀ q : ℕ} {L' : Library} {u : Plugs.Source W} {O : Press.Kit W}
  {E₀ : h.Printer} {books : Thresholds.Book} {out : Axis.Tape}
  {bits : Array Bool} {book : Commit.Book}
namespace Printer
variable {h}
variable {a₁' : ℕ} {ask : Shelf.Get W}
  {cab : Press.Cabinet W} {roll : Press.Roll W} {Y : (B.view ε).Day Z}

attribute [local irreducible] Press.add Delta.send

theorem Installed.action (maker : E₀.Installed O ask a₁')
    (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (lt : i < k+1) (names : T.rows B.days = Z)
    (pending : E₀.writing O ε ask c B T Z i roll) (bits : Array Bool) :
    let run := (Press.send ask).run (roll,descriptor (h.book bits) Z i)
    if i+1 < k+1 then
      run.1.2.1 = false ∧ E₀.writing O ε ask c B T Z (i+1) run.1.1 ∧
        run.2 ≤ a₁'+100
    else
      run.1.2.1 = true ∧ E₀.online O ε ask c (B.next Y) T run.1.1 ∧
        Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt run.1.2.2 ∧
        run.1.2.2.size ≤ 4*multiple B ε*(2*k+1) ∧ run.2 ≤ a₁'+changes B ε c := by
  obtain ⟨l,r,produce,cap,rfl⟩ := maker.read
  rcases roll with ⟨K,A,t,u⟩
  simp only [writing] at pending
  obtain ⟨eq,kept,base⟩ := pending
  change A = O at eq
  subst A
  obtain ⟨same,saved,fee⟩ := produce.imprint maker.size cap kept lt (h.book bits)
  rw [names] at same saved fee
  have sent := Delta.sent Y paired lt base bits
  dsimp only at sent ⊢
  rw [Press.send_eq]
  dsimp only [writing,online,cabinet]
  split
  · next more =>
    rw [ite_eq_left more] at sent
    obtain ⟨flag,live,cost⟩ := sent
    refine ⟨flag,⟨same,saved,live⟩,?_⟩
    exact (Nat.add_le_add_right (Nat.add_le_add fee cost) 1).trans (by omega)
  next last =>
    rw [ite_eq_right last] at sent
    obtain ⟨flag,live,ed,small,cost⟩ := sent
    have size : B.days*(k+1)+i+1 = (B.next Y).days*(k+1) := by
      change _ = (B.days+1)*(k+1)
      rw [Nat.succ_mul]; omega
    rw [size] at saved
    refine ⟨flag,⟨saved.listed,same,saved.physical,live⟩,ed,small,?_⟩
    exact (Nat.add_le_add_right (Nat.add_le_add fee cost) 1).trans
      (by unfold changes multiple; omega)

end Printer
end GMP.Panels.FrozenChart
