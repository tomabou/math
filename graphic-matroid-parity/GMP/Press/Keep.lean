import GMP.Press.Tape

/-! # Both new cells arise from the same step of the writer -/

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

theorem another {X : Type} {x : Array X} {y : ℕ → ℕ → X}
    (size : x.size = i*(k+1)+d)
    (slot : ∀ j a, a < k+1 → j*(k+1)+a < i*(k+1)+d → x[j*(k+1)+a]? = some (y j a))
    (hd : d < k+1) :
    ∀ j a, a < k+1 → j*(k+1)+a < i*(k+1)+d+1 →
      (x.push (y i d))[j*(k+1)+a]? = some (y j a) := by
  intro j a ha lt
  rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with eq | prev
  · rw [show j*(k+1)+a = x.size from eq.trans size.symm,Array.getElem?_push_size]
    obtain ⟨rfl,rfl⟩ := Keys.Index.addr_unique ha hd eq
    rfl
  have l : j*(k+1)+a < x.size := prev.trans_eq size.symm
  rw [Array.getElem?_push_lt l,← Array.getElem?_eq_getElem l,slot j a ha prev]

theorem InPrint.extended (ok : E₀.InPrint T (i*(k+1)+d) books out) (hd : d < k+1) :
    E₀.InPrint T (i*(k+1)+d+1) (Press.extend books (E₀.pages T i d))
      (out.push (E₀.printCell (T.rows i) d)) :=
  ⟨⟨by rw [Array.size_push,ok.physical.size],
    another ok.physical.size (y := fun j a => E₀.printCell (T.rows j) a) ok.physical.cell hd⟩,
    ok.high,ok.span,by simp [Press.extend,ok.size],another ok.size ok.cell hd⟩

theorem Produces.imprint (maker : E₀.Produces get O c)
    (dim : O.1.1.1.1 = n) (cap : ∀ x, (Press.sheetCode.run x).2 ≤ q)
    (ok : E₀.InPrint T (i*(k+1)+d) books out) (hd : d < k+1) (book : Commit.Book) :
    let run := Press.add get ((books,O,out),descriptor book (T.rows i) d)
    run.1.2.1 = O ∧ E₀.InPrint T (i*(k+1)+d+1) run.1.1 run.1.2.2 ∧
      run.2 ≤ 4*c + q + 17 := by
  obtain ⟨eq,fee⟩ := maker.sectionAt (T.rows i) d book
  dsimp only at eq fee ⊢
  rw [Press.add_eq _ _ eq dim]
  refine ⟨rfl,ok.extended hd,?_⟩
  have lim := cap ((n,d),E₀.printCell (T.rows i) d)
  change _ + ((Press.sheetCode.run ((n,d),E₀.printCell (T.rows i) d)).2 + 9 + 1) + 1 ≤ _
  omega

end Printer
end GMP.Panels.FrozenChart
