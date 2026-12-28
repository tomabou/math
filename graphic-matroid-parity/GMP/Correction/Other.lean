import GMP.Correction.Separation

/-!
# Equality with the physical product away from a common shell

A late entrance has zero ordinary signal. Its sole possible link is
in its own shell, hence it also contributes zero here.
-/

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

variable {e₀ : h.Badge}

theorem postponed_signal (named : h.Named c₁ v₁) (late : Contact.late v₁ = true) :
    h.ordinarySignal c₁ = 0 := by
  obtain ⟨J,j,_,after,rfl,_⟩ := named.postponed late
  have z : j-1 ≠ 0 := by omega
  simp [inlet,ordinarySignal,future,UMP.Shell.Chain.later,z]

theorem different (l : h.allocatedRow e₀.row) (s : h.allocatedRow w)
    (level : h.rank e₀.row = h.rank w+1) (plain : h.suspended w = false)
    (far : h.Apart e₀.row w) :
    h.plate (h.upperPort e₀) (h.lowerPort (h.token w)) =
      h.rawProduct (h.upperPort e₀) (h.lowerPort (h.token w)) := by
  have pos : 0 < h.rank e₀.row := by omega
  have left : h.Named (h.upperPort e₀) (h.upTag e₀.row) :=
    h.socket_named (e := e₀) rfl l false (fun _ => pos)
  have tie : h.age (h.upperPort e₀) + h.age (h.lowerPort (h.token w)) = 2*k+1 := by
    change h.age (h.upper e₀.row e₀.actual) + h.age (h.lowerFace w false) = _
    rw [h.lower_age]
    have := h.upper_age pos e₀.actual
    omega
  have sep : Contact.common (h.upTag e₀.row) (h.loTag w) = false := by
    rcases far with z|ne
    · simp [Contact.common,upTag,z]
    simp [Contact.common,upTag,loTag,Ne.symm ne]
  rw [← left.joined (h.lo_mark s) tie]
  unfold suspended at plain
  cases old : Contact.late (h.upTag e₀.row)
  · simp [joinAt,old,plain,sep]
  have link : Contact.link (h.upTag e₀.row) (h.loTag w) = 0 := by
    obtain ⟨J,j,_,_,_,eq⟩ := left.postponed old
    have nz : h.crest e₀.row ≠ 0 := ne_of_eq_of_ne (congrArg (fun m : Mark => m.1) eq) (h.id_pos J).ne'
    have ne := far.resolve_left nz
    simp [Contact.link,upTag,loTag,Ne.symm ne]
  simp only [joinAt,old,ite_true,link]
  rw [h.factor_raw]
  simp [h.postponed_signal left old]

end GMP.Panels.FrozenChart
