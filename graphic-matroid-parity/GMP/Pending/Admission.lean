import GMP.Pending.Potential

/-!
# Valid indices and end pairs

Either the row carries tree positions, in which case the two
tokens of each chord are partners, or it carries auxiliary paths,
in which case the second token is the station.
-/

namespace GMP.Records

open GMP.Queries GMP.Tour GMP.Cords
open GMP.Queries.Tracks (Pairs)
open GMP.Four (Quad Pattern)

variable {i j n m : ℕ} {p : Pairs} {q : Quad ℕ}

def Bounded (n m : ℕ) (q : Quad ℕ) := ∀ t, q.region t → t < room n m

theorem chord_fits (s : Cords.fits n m p) : Bounded n m ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩ := by
  change ∀ i ∈ [p.1.1,p.1.2,p.2.1,p.2.2], i < room n m at s
  intro t v
  apply s
  simpa [Quad.region] using v

theorem limb_fits (l : i < room n m) (r : j < room n m) : Cords.fits n m (limb n i j) := by
  change ∀ t ∈ [i,n,j,n], t < room n m
  intro t u
  have d : n < room n m := by unfold room; omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl <;> assumption

theorem Bounded.fits (ok : Bounded n m q) (p : Pattern) (b : Bool) :
    Cords.fits n m (limb n ((q.perm p).start b) ((q.perm p).stop b)) := by
  have use : Bounded n m (q.perm p) := by rwa [Bounded,Four.Quad.perm_region]
  exact limb_fits (use _ (Four.Quad.start_in _ _)) (use _ (Four.Quad.stop_in _ _))

end GMP.Records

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

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}

open GMP.Four (Pattern Quad)
open GMP.Records (Twin Details)
open GMP.Queries.Tracks (Badge)
variable {pairing : Pattern} {slot : Tracks.Badge} {aid : Bool}
  {accept accept' : Row n m → Pattern → Prop}
  {array : Posts.ArrayOf Tracks.Badge} {tax : Records.Fees}

namespace Bag

variable {h} (B : h.Bag)

theorem quad_bounded (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (on : B.sense false r) :
    Records.Bounded n m (h.quad S true r) :=
  Records.chord_fits (B.body_fits lib stored on true (by simp))

theorem copy_fits (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (on : B.sense false r) (p : Pattern) (b : Bool) :
    Cords.fits n m (h.copyAt S r p b).2.2 := by
  dsimp only [copyAt]
  split
  · exact B.body_fits lib stored on true (by simp)
  exact (B.quad_bounded lib stored on).fits _ _

theorem end_pair (lbl : B.Labels α) (side : α.1 = true) :
    Tracks.OneEnd n B.activeAt true (Cords.span (n,α)) := by
  rcases lbl.correct with nil|⟨x,eq,_,tree⟩
  · simp only [Cords.span,nil,ite_true]
    exact (Tour.partner_vertex _ (Nat.lt_succ_self n)).symm
  simp only [Cords.span,Rays.endpoints,← eq,ite_eq_right (Names.positive x).ne']
  have live : B.activeAt (edgeNo x) = true := (onTree_at _).trans (tree.trans side)
  exact (Tour.partner_active live (n+1) false).symm

theorem copy_legal (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (on : B.sense false r) (p : Pattern) (b : Bool) :
    Tracks.Legal n m B.activeAt (decide (h.rank r % 2 = 0)) (h.copyAt S r p b).2.2 := by
  refine ⟨B.copy_fits lib stored on p b,?_⟩
  dsimp only [copyAt]
  by_cases even : h.rank r % 2 = 0
  · rw [ite_eq_left even,decide_eq_true even]
    have lab := B.admit_list lib stored on true (by simp)
    have side := h.list_side S true r
    rw [decide_eq_true even] at side
    exact ⟨B.end_pair lab.left side.1,B.end_pair lab.right side.2⟩
  rw [ite_eq_right even,decide_eq_false even]
  exact ⟨rfl,rfl⟩

end Bag
end GMP.Panels.FrozenChart

/-!
# Validity on every earlier date

A block of the color index is reserved for each pair of a level
and a private flag. The orientation of this block depends only
on the level. Every surviving name may be queried in each of
the older orders retained by the ledger.
-/

namespace GMP.Records

open GMP.Queries

def treeBlock (n : ℕ) (c : ℕ) : Bool := decide ((c / (2*Tracks.span n))/2%2 = 0)

theorem tree_id {n i j : ℕ} (lt : j < 2*Tracks.span n) :
    treeBlock n (i*(2*Tracks.span n)+j) = decide (i/2%2 = 0) := by
  have pos := Nat.zero_lt_of_lt lt
  rw [treeBlock,Nat.mul_comm i,Nat.mul_add_div pos,Nat.div_eq_of_lt lt,Nat.add_zero]

end GMP.Records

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

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}

open GMP.Four (Pattern Quad)
open GMP.Records (Twin Details)
open GMP.Queries.Tracks (Badge)
variable {pairing : Pattern} {slot : Tracks.Badge} {aid : Bool}
  {accept accept' : Row n m → Pattern → Prop}
  {array : Posts.ArrayOf Tracks.Badge} {tax : Records.Fees}

namespace Bag

variable {h} (B : h.Bag)

variable {l l' : Tracks.Ledger G} {ids : Array ℕ} {Z : Commit.Positions (Row n m)}

structure Diary (l : Tracks.Ledger G) : Prop where
  current : l.tree l.time = B.activeAt
  prior : ∀ i ≤ l.time, ∃ B' : h.Bag, l.tree i = B'.activeAt ∧
    ∀ w, B.sense false w → B'.sense false w

namespace Diary

variable {B : h.Bag} (diary : B.Diary l)

theorem initial (now : l.tree l.time = B.activeAt) (t : l.time = 0) :
    B.Diary l := by
  refine ⟨now,?_⟩
  intro i hi
  rw [show i = l.time by omega]
  exact ⟨B,now,fun _ a => a⟩

include diary

theorem today : Tour.Realizes G B.activeAt l.rot (l.pos l.time) := by
  rw [← diary.current]
  exact l.real _ le_rfl

theorem advance (Y : (B.view false).Day Z) (step : l.Goes l' ids)
    (now : l'.tree l'.time = (B.next Y).activeAt) : (B.next Y).Diary l' := by
  refine ⟨now,?_⟩
  intro i hi
  rcases hi.eq_or_lt with eq|lt
  · exact ⟨_,eq ▸ now,fun _ a => a⟩
  have old : i ≤ l.time := Nat.le_of_lt_succ (lt.trans_eq step.time)
  obtain ⟨P,e,live⟩ := diary.prior i old
  exact ⟨P,(step.tree _ old).trans e,fun _ a => live _ (B.next_live Y a)⟩

theorem allowed (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (on : B.sense false r) (p : Pattern) (b : Bool) (i : ℕ) (hi : i ≤ l.time) :
    Tracks.Legal n m (l.tree i) (decide (h.rank r % 2 = 0)) (h.copyAt S r p b).2.2 := by
  obtain ⟨P,e,live⟩ := diary.prior i hi
  rw [e]
  exact P.copy_legal lib stored (live r on) p b

end Diary
end Bag
end GMP.Panels.FrozenChart

/-!
# Tables admitted for geometric search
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

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}

open GMP.Four (Pattern Quad)
open GMP.Records (Twin Details)
open GMP.Queries.Tracks (Badge)
variable {pairing : Pattern} {slot : Tracks.Badge} {aid : Bool}
  {accept accept' : Row n m → Pattern → Prop}
  {array : Posts.ArrayOf Tracks.Badge} {tax : Records.Fees}

namespace Bag

variable {h} (B : h.Bag)

variable {l l' : Tracks.Ledger G} {ids : Array ℕ} {Z : Commit.Positions (Row n m)}

theorem admits (pos : 0 < k) (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (diary : B.Diary l) (log : h.Logged S accept array) :
    Tracks.Admitted l (Records.treeBlock n) (Tracks.board n m (2*k+1)).C
      (Bounds.length n m)
      (Tracks.all (Tracks.span n) (Classes.table Tracks.blank array) (B.view false).initial) := by
  rintro z ⟨x,yes,sitting,j,hj,idx⟩
  have on : B.sense false x := ((B.view false).keeps x).mp yes
  obtain ⟨p,_,_,b,slot⟩ := log.locate sitting
  have tag := log.tags x
  rw [tag] at idx
  refine ⟨?_,?_,?_⟩
  · rw [idx]
    exact Tracks.lane (m := m) (h.port_range pos x) hj
  · rw [slot]
    change h.crest x + 1 < numRows n m + 2
    have := h.crest_limit (B.known on)
    omega
  intro i old
  unfold Tracks.ok
  rw [slot,idx,Records.tree_id hj,h.block_parity]
  exact diary.allowed lib stored on p b i old

end Bag
end GMP.Panels.FrozenChart
