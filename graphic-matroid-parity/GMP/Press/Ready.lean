import GMP.Press.Print

/-! # Preparing a reader of physical tokens -/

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

theorem price (c : ℕ) : ∃ d,
    ∀ {W : Type} {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
      {h : FrozenChart G s t k a} {get : Plugs.Get W} {w₀ : W}
      {L : Library} {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ},
      Valid h L → Tree.Chart G s R →
      Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt P) →
      h.Extracts get w₀ c → h.ReadyToRead get (h.stems L R P w₀) (d * batchWidth n m) := by
  obtain ⟨u,out⟩ := outside_price
  obtain ⟨v,proj⟩ := project_price
  obtain ⟨a₀,cost⟩ := planCode.bounded
  obtain ⟨b₀,bound⟩ := restrictCode.bounded
  refine ⟨a₀+b₀+5+2*(c+(50501+2*u+4*v)),?_⟩
  intro W n m k G s t a h get w L R P rot lib base order active
  exact h.scheduled_at lib base order active out proj cost bound

def fromKit (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (ok : h.ReadyToRead get (h.stems L' R P w₀) c) : h.Printer where
  print b r := Press.issued get (h.stems L' R P w₀,S) b r.val
  shown := by
    intro b r on shape
    have s := (ok (true,r)).2.1
    have t : h.Scheduled (true,r) (cached
      (Press.first (primeOne get (h.stems L' R P w₀,true,r.val)).1.2 r.val) r.val) := by
      simp only [Commit.address,cached,Press.first,matchesName,decide_true] at s ⊢
      exact s
    exact h.flagged lib stored (o := (true,r)) (T := Press.first _ r.val) t on b shape

def Produces (E₀ : h.Printer) (ask : Get W) (K : Press.Kit W) (price : ℕ) :=
  ∀ b r, (Press.record ask (K,b,r.val)).1 = (K,E₀.face b r) ∧
    (Press.record ask (K,b,r.val)).2 ≤ price

theorem produces (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (ok : h.ReadyToRead get (h.stems L' R P w₀) c)
    (limit : ∀ z, (Plugs.selectCode.run z).2 ≤ q) :
    (fromKit lib stored ok).Produces get (h.stems L' R P w₀,S) (c*(k+1)+q+2) := by
  intro b r
  exact Press.one limit b (ok (true,r)).1 (ok (true,r)).2.2

end Printer
end GMP.Panels.FrozenChart

