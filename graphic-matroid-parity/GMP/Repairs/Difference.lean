import GMP.Repairs.Write

/-!
# Completeness of the two registered paths

For a private lookup each slot gives the exact bit. For a tree
row the same is true because the two records are identical.
For a nontree row with physical lookup, their sum gives this bit.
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

variable {sel : ℕ} {issue : Short.Issue} {y₀ : Records.Shelf} {c₀ : ℕ}
  {α₀ : Four.Pattern}

variable {ban : Classes.Ban}

namespace Inquiry
variable {B} (msg : B.Inquiry false D₁ r w sel ban)
  (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
  (day : Tour.Realizes G B.activeAt rot rank)

include msg

theorem known_slot (valid : Posts.Permitted D₁ ban r₃)
    (level : h.rank r = h.rank r₃+1) (side : h.suspended r₃ = b)
    (fee : (B.filterAt r w sel b).1 = true) (p : Pattern) (i : Bool) :
    B.assess S rank r w sel b (h.copyAt S r₃ p i) =
      B.wanted false D₁ r w sel r₃ := by
  rw [assess,Cords.read,ite_eq_left fee]
  exact (msg.private_hit valid level side fee).symm

include lib stored day

theorem cover_slot (valid : Posts.Permitted D₁ ban r₃) (level : h.rank r = h.rank r₃+1)
    (side : h.suspended r₃ = b) (p : Pattern) :
    let F := fun j => B.assess S rank r w sel b (h.copyAt S r₃ p j)
    let x := B.wanted false D₁ r w sel r₃
    (∀ j, F j = x) ∨
      (h.rank r₃ % 2 ≠ 0 ∧ (B.filterAt r w sel b).1 = false ∧ F false + F true = x) := by
  by_cases even : h.rank r₃ % 2 = 0
  · left
    intro j
    exact msg.evaluation lib stored day valid level side rfl
      (by dsimp only [copyAt]; rw [ite_eq_left even])
  cases test : (B.filterAt r w sel b).1 with
  | true => exact .inl (msg.known_slot valid level side test p)
  | false =>
    refine .inr ⟨even,rfl,?_⟩
    simp only [assess,Cords.read,test,Bool.false_eq_true,ite_false]
    exact (summed S rank _ even p).trans (msg.contact_score lib stored day valid level side test)

theorem cover (log : h.Logged S accept array)
    (valid : Posts.Permitted D₁ ban r₃) (nz : B.wanted false D₁ r w sel r₃ ≠ 0) :
    ∃ u, Posts.Selects (Classes.table Tracks.blank array)
      (B.inquiry false r w sel ban) (B.assess S rank r w sel) r₃ u := by
  obtain ⟨_,loc⟩ := msg.indexed log.tags nz
  obtain ⟨p,_,eq⟩ := log.row r₃
  have exist : ∃ i, B.assess S rank r w sel (h.suspended r₃) (h.copyAt S r₃ p i) ≠ 0 := by
    rcases msg.cover_slot lib stored day valid (msg.next_level nz) rfl p with a|⟨_,_,e⟩
    · exact ⟨false,(a false).trans_ne nz⟩
    by_contra! bad
    exact nz (e.symm.trans (by dsimp only; rw [bad,bad,add_zero]))
  obtain ⟨i,yes⟩ := exist
  refine ⟨_,h.suspended r₃,⟨loc.1,?_⟩,yes⟩
  rw [eq]
  cases i
  · exact .inl rfl
  exact .inr rfl

end Inquiry
end Bag
end GMP.Panels.FrozenChart

/-!
# A spurious hit meets both paths

The two auxiliary tests have equal values when their sum is zero.
The returned slot certifies that at least one is nonzero. Private
lookups and tree rows cannot yield a spurious hit.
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

variable {sel : ℕ} {issue : Short.Issue} {y₀ : Records.Shelf} {c₀ : ℕ}
  {α₀ : Four.Pattern}

variable {ban : Classes.Ban}

def offer (S : Plugs.Store) (rank : ℕ → ℕ) (D : Front (Row n m))
    (r w : Row n m) (sel : ℕ) (ban : Classes.Ban) (array : Posts.ArrayOf Tracks.Badge)
    (i : Row n m) (slot : Tracks.Badge) :=
  Posts.Permitted D ban i ∧ Posts.Selects (Classes.table Tracks.blank array)
    (B.inquiry false r w sel ban) (B.assess S rank r w sel) i slot

structure Duplicate (S : Plugs.Store) (rank : ℕ → ℕ)
    (accept : Row n m → Pattern → Prop) (array : Posts.ArrayOf Tracks.Badge)
    (r w y : Row n m) (sel : ℕ) (slot : Tracks.Badge) : Prop where
  level : h.rank r = h.rank y + 1
  tested : B.Tested y
  left : B.purpose r w sel ≠ 1 → ¬B.Latched r ∧ h.Apart r y
  right : B.purpose r w sel ≠ 0 → ¬B.Latched w ∧ h.Apart w y
  pair : ∃ p, (p = .base ∨ accept y p) ∧
    Classes.table Tracks.blank array y.val = h.pairAt S y p ∧
    (∃ j, slot = h.copyAt S y p j) ∧
    ((h.quad S true y).perm p).Both (h.cutAt rank r w (B.purpose r w sel))

namespace Inquiry
variable {B} (msg : B.Inquiry false D₁ r w sel ban)
  (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
  (day : Tour.Realizes G B.activeAt rot rank)

include msg

theorem selected (log : h.Logged S accept array)
    (hit : B.offer S rank D₁ r w sel ban array r₃ slot) :
    B.sense false r₃ ∧ h.rank r = h.rank r₃+1 ∧
      ∃ p b, slot = h.copyAt S r₃ p b := by
  obtain ⟨u,loc,_⟩ := hit.2
  obtain ⟨p,_,_,copy⟩ := log.locate loc
  exact ⟨B.kept_at msg.refines hit.1.1,(msg.location log.tags loc).1,p,copy⟩

include lib stored day

theorem duplicate (log : h.Logged S accept array)
    (hit : B.offer S rank D₁ r w sel ban array r₃ slot)
    (zero : B.wanted false D₁ r w sel r₃ = 0) :
    B.Duplicate S rank accept array r w r₃ sel slot := by
  obtain ⟨b,loc,nz⟩ := hit.2
  obtain ⟨grade,side⟩ := msg.location log.tags loc
  obtain ⟨p,auth,tbl,i,rfl⟩ := log.locate loc
  rcases msg.cover_slot lib stored day hit.1 grade side p with ex|⟨odd,phys,sum⟩
  · exact (nz ((ex i).trans zero)).elim
  obtain ⟨off,x,y⟩ := msg.passage hit.1 grade side phys
  have on := B.kept_at msg.refines hit.1.1
  have bd := h.rank_bound r
  have even : h.rank r % 2 = 0 := by omega
  have up : B.Upper r w := ⟨msg.first,msg.second,msg.same,msg.high,even⟩
  refine ⟨grade,⟨on,by omega,off,odd⟩,x,y,p,auth,tbl,⟨i,rfl⟩,?_⟩
  intro j
  have agree : ∀ a d : Bit, a+d = 0 → a = d := by decide
  have e := agree _ _ (sum.trans zero)
  let F (t : Bool) := B.assess S rank r w sel b (h.copyAt S r₃ p t)
  have both : F j ≠ 0 := by
    have v : F false = F true := e
    have g : F i ≠ 0 := nz
    cases j <;> cases i <;> first | exact g | exact v.trans_ne g | exact v.symm.trans_ne g
  apply (up.reading lib stored day on odd p j _).mp
  simpa only [F,assess,Cords.read,phys,Bool.false_eq_true,ite_false,raysAt,bundleAt] using both

end Inquiry
end Bag
end GMP.Panels.FrozenChart
