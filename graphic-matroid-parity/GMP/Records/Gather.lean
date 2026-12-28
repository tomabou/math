import GMP.Records.Routing

namespace GMP.Records

open GMP.Queries.Digit (Bit)
open GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode
open GMP.Queries GMP.Cords
open GMP.Queries.Anchor (Tuple tokens)
open GMP.Queries.Tracks (Pairs)
open GMP.Panels.Dispatch (Request Keys)
open GMP.Plugs (Record)

variable {i j n m c d k L : ℕ} {p q : Pairs} {v : Tracks.Rays}
  {a b : Bool} {pos rot : ℕ → ℕ} {G : Instance (Fin n) (Fin m)}
  {E W X Y Z U V : Type} {reader : E → Digit} {f : Digit}

theorem flag_pad (vr : ReadsRank (room n m) c f pos)
    (l : Cords.fits n m p) (r : Cords.fits n m q) :
    (flag f ((n,p),n,q,Cords.empty n)).1 = decide (Cords.touch pos p q ≠ 0) ∧
      (flag f ((n,p),n,q,Cords.empty n)).2 ≤ checkCost c := by
  have h := flag_spec (n := n) vr l (Cords.pair_fits r (Cords.dummy n m))
  have eq : Cords.both pos p (q,Cords.empty n) = Cords.touch pos p q :=
    (Cords.split_columns pos p q (Cords.empty n)).trans (by rw [Cords.padded,add_zero])
  exact ⟨h.1.trans (congrArg (fun z : Bit => decide (z ≠ 0)) eq),h.2⟩

end GMP.Records

/-!
# Decoding a successful registry lookup

The first flag only uses the first column. It distinguishes which
of the two cuts meets the returned auxiliary edge when the sum
meets it. The full answers use the virtual matrix in either case.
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

variable {J K : h.Peak} {p : h.Loose}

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

namespace Bag

variable {h} (B : h.Bag)

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple} {l₁ : Tracks.Ledger G}
  {tab : Classes.Table Tracks.Badge} {sel : ℕ} {ban : Classes.Ban}

open GMP.Reduction.ArrayCode GMP.Records
variable {E₀ : Type} {reader : E₀ → Digit} {ρ : Digit} {e₀ : E₀} {c₀ : ℕ}

variable {d₀ u₀ : ℕ} {y₀ : Records.Shelf} {row : Tracks.Badge}

noncomputable def response (S : Plugs.Store) (rank : ℕ → ℕ) (r w r₃ : Row n m)
    (row : Tracks.Badge) : Posts.Data :=
  (r₃.val,((B.view false).virtual.A r r₃,(B.view false).virtual.A w r₃),
    decide (Cords.touch rank row.2.2 (body h S false r) ≠ 0),false)

theorem offered (seen : tables y₀ = cells h S R) (id : row.1 / d₀ = r₃.val) :
    prepare (d₀,tables y₀,B.inquiry false r w sel ban,row) =
      (r₃.val,(Records.order (cells h S R,r.val,r₃.val),
        Records.order (cells h S R,w.val,r₃.val)),
        (n,row.2.2),n,body h S false r,Cords.empty n) := by
  rw [seen]
  simp only [Records.prepare,id]
  rfl

theorem gather (price : Rays.Charges) (cap : ∀ x, (prepareCode.run x).2 ≤ u₀)
    (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S) (base : Tree.Chart G s R)
    (day : Tour.Realizes G B.activeAt rot rank)
    (seen : tables y₀ = cells h S R)
    (vr : Tour.ReadsRank (Tour.room n m) c₀ (Records.index y₀) rank)
    (l : B.sense false r) (s : B.sense false w) (same : h.rank r = h.rank w)
    (live : B.sense false r₃) (level : h.rank r = h.rank r₃ + 1)
    (id : row.1 / d₀ = r₃.val) (bound : Cords.fits n m row.2.2) :
    Posts.Reads (Records.decode d₀) y₀ (B.inquiry false r w sel ban,row)
      (B.response S rank r w r₃ row) (reportCost u₀ (entryCost price c₀) (checkCost c₀)) := by
  have left := B.read_entry price lib stored base day vr l live level
  have right := B.read_entry price lib stored base day vr s live (same.symm.trans level)
  have valid := B.body_fits lib stored l false (by omega)
  have check := flag_pad vr bound valid
  have eq := B.offered (r := r) (w := w) (sel := sel) (ban := ban) seen id
  have result := Records.decoded cap eq left right check
  exact result

end Bag
end GMP.Panels.FrozenChart
