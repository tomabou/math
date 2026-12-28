import GMP.Correction.Rows

/-! # Admissible columns on each retained tour -/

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

variable {sel : ℕ} {ban : Classes.Ban} {A : h.Bag} {cut : Anchor.Cuts}
  {axes : Row n m → List ℕ} {tab : Classes.Table Tracks.Badge}
namespace Bag
variable {h}

def tagNo (h : FrozenChart G s t k a) (r : Row n m) (b : Bool) (j : ℕ) :=
  (2*(h.rank r-1)+b.toNat)*(2*Tracks.span n)+j

namespace Inquiry
variable (msg : B.Inquiry ε D₁ r w sel ban) {E₀ : h.Printer}
include msg

theorem actionable (tags : ListedRows h S tab) (hj : j < 2*Tracks.span n)
    {v : Tracks.Badge}
    (permitted : Tracks.allowed (Tracks.span n) tab D₁ ban (tagNo h r b j)
      (tagNo h r b j,v)) :
    ∃ i, Posts.Permitted D₁ ban i ∧ v = listed h S i ∧
      h.rank r = h.rank i+1 ∧ h.suspended i = b := by
  obtain ⟨i,yes,slot⟩ := Tracks.allowed.same (d := Posts.block (B.inquiry ε r w sel ban) b)
    hj permitted
  exact ⟨i,yes,tags.slot slot,msg.location tags.tags slot⟩

theorem feedback (flight : T.Travels ε B ℓ) (lib : Valid h L)
    (stored : Materialized (k,L,h.pack.1.1) S)
    (old : i ≤ ℓ.time) (simple : (T.spot i).SimpleAt ε)
    (tags : ListedRows h S tab) (hj : j < 2*Tracks.span n)
    (lc : tagNo h r b j < N) (E₀ : h.Printer) :
    Thresholds.Represents (Thresholds.cuts N (k+1) (ℓ,E₀.pages T) i) (tagNo h r b j) limit
      (ℓ.pos i) (B.dispatchAt S r w sel b)
      (Tracks.allowed (Tracks.span n) tab D₁ ban (tagNo h r b j))
      (Classes.gate (B.filterAt r w sel b).1 j (B.markOn ε D₁ r w sel)) := by
  have eq : Classes.family (tagNo h r b j) = Classes.family j :=
    Tracks.family_eq _ _ _
  rw [Thresholds.Represents,eq]
  split
  · next privateLane =>
    intro v valid
    obtain ⟨t,open₀,rfl,adj,flag⟩ := msg.actionable tags hj valid
    exact msg.private_gate open₀ adj flag privateLane
  next other =>
    have family := Bool.eq_false_iff.mpr other
    cases side : (B.filterAt r w sel b).1
    · have bound : h.rank r - 1 < k+1 := by have := h.rank_bound r; omega
      have grade : h.rank r = h.rank r-1+1 := by have := msg.high; omega
      have drift := E₀.opens (limit := limit) flight lib stored old simple bound lc
        (Thresholds.lane_level hj)
      obtain ⟨f,flat,calc₀⟩ := drift.mixed msg.first msg.second grade msg.same D₁
        (B.purpose r w sel)
      refine ⟨f,flat,?_⟩
      intro v hv
      obtain ⟨t,open₀,rfl,adj,flag⟩ := msg.actionable tags hj hv
      have contact := msg.orig simple lib stored (flight.tours old)
        (fun _ v => flight.persists old v) open₀ adj flag side
      have low : B.ordinary ε (h.rank r-1) t :=
        ⟨B.kept_at msg.refines open₀.1,by omega,(msg.passage open₀ adj flag side).1⟩
      have value := calc₀ t low
      rw [← contact] at value
      simp only [Classes.gate,family,side,↓reduceIte,markOn_listed,dispatchAt,Cords.signal,
        Bool.false_eq_true]
      exact value
    · apply Lift.static
      intro v _
      simp only [Classes.gate,family,side,↓reduceIte,dispatchAt,Cords.signal,Bool.false_eq_true]
      change 0 = Cords.both (ℓ.pos i) v.2.2 (Cords.empty n,Cords.empty n)
      rw [Cords.split_columns,Cords.padded,add_zero]

end Inquiry
end Bag
end GMP.Panels.FrozenChart
