import GMP.Crossings

/-!
# What it means to justify an edit

An open issue names a concrete table slot and a pairing with a
hit on both auxiliary edges. Justification depends on the tested
columns and row, so it is independent of the pending-set bitmap.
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

def modeOf (sel : ℕ) := if sel = 4 then 0 else sel

noncomputable def ticket (r w y : Row n m) (sel : ℕ) : Short.Issue :=
  Short.issue (Dispatch.keys (B.view false).virtual r w) y.val sel

noncomputable def trialCut (h : FrozenChart G s t k a) (rank : ℕ → ℕ) (r w : Row n m) (sel : ℕ) :=
  h.cutAt rank r w (modeOf sel)

def pending (S : Plugs.Store) (rank : ℕ → ℕ)
    (accept : Row n m → Pattern → Prop) : Posts.OpenAt Tracks.Badge :=
  fun a t => ∃ r w y sel p,
    t = B.ticket r w y sel ∧ (p = .base ∨ accept y p) ∧
    Classes.table Tracks.blank a y.val = h.pairAt S y p ∧
    ((h.quad S true y).perm p).Both (trialCut h rank r w sel)

def justified (S : Plugs.Store) (rank : ℕ → ℕ)
    (accept : Row n m → Pattern → Prop) (t : Short.Issue) :=
  ∃ r w y sel, t = B.ticket r w y sel ∧ B.Upper r w ∧ B.Tested y ∧
    Four.Review (accept y) (h.quad S true y) (trialCut h rank r w sel)

theorem ticket_injective {i j : ℕ} {x₁ x₂ y₁ y₂ z₁ z₂ : Row n m}
    (eq : B.ticket x₁ y₁ z₁ i = B.ticket x₂ y₂ z₂ j) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ ∧ i = j :=
  ⟨Fin.ext (congrArg (fun t => t.2.2.1) eq),Fin.ext (congrArg (fun t => t.2.2.2.1) eq),
    Fin.ext (congrArg (fun t => t.2.1) eq),congrArg (fun t => t.2.2.2.2) eq⟩

theorem force_original
    (active : B.pending S rank accept array issue)
    (approved : B.justified S rank accept issue) :
    ∃ r w y sel, issue = B.ticket r w y sel ∧ B.Upper r w ∧ B.Tested y ∧
      Classes.table Tracks.blank array y.val = h.pairAt S y .base ∧
      accept y (Four.Scene.fix (h.quad S true y) (trialCut h rank r w sel)) := by
  obtain ⟨r,w,y,u,p,eq,was,tbl,both⟩ := active
  obtain ⟨i,j,v,a,other,call,tested,ok⟩ := approved
  obtain ⟨rfl,rfl,rfl,rfl⟩ := B.ticket_injective (eq.symm.trans other)
  have e := was.resolve_right (fun valid => ok.cannot p valid both)
  subst p
  exact ⟨r,w,y,u,eq,call,tested,tbl,ok.repair both⟩

end Bag
end GMP.Panels.FrozenChart

/-!
# Choosing the new pairing at the recorded terminals
-/

namespace GMP.Four.Scene

theorem fix_boolean (q : Quad ℕ) (f : ℕ → Bool) :
    (if decide (f q.a ≠ f q.c) then Pattern.reverse else .across) = fix q f := by
  by_cases e : f q.a = f q.c <;> simp [fix,change,e]

theorem fix_ne (q : Quad ℕ) (f : ℕ → Bool) : fix q f ≠ .base := by
  unfold fix change
  split <;> trivial

end GMP.Four.Scene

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

theorem repair_query (seen : Records.tables y₀ = cells h S R)
    (r w r₃ : Row n m) (sel : ℕ) :
    let q := h.quad S true r₃
    Records.revision ((Records.tables y₀).2,B.ticket r w r₃ sel) =
      (Records.details (h.docket S r₃),(n,Records.limb n q.a q.c),n,
        h.bundleAt S r w (modeOf sel)) := by
  rw [seen]
  rfl

theorem decide_repair (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (day : Tour.Realizes G B.activeAt rot rank)
    (vr : Tour.ReadsRank (Tour.room n m) c₀ (Records.index y₀) rank)
    (up : B.Upper r w) (tested : B.Tested r₃) (sel : ℕ) :
    let q := h.quad S true r₃
    let f := trialCut h rank r w sel
    let req := ((n,Records.limb n q.a q.c),n,h.bundleAt S r w (modeOf sel))
    (Records.flag (Records.index y₀) req).1 = decide (f q.a ≠ f q.c) ∧
      (Records.flag (Records.index y₀) req).2 ≤ Records.checkCost c₀ := by
  have a := B.body_fits lib stored up.first false (fun _ => up.pos)
  have b := B.body_fits lib stored up.second false (fun _ => up.pos.trans_eq up.same)
  have q := B.quad_bounded lib stored tested.1
  have row := Records.limb_fits (q _ (.inl rfl)) (q _ (.inr (.inr (.inl rfl))))
  have col := Cords.bundle_fits a b (modeOf sel)
  have check := Records.flag_spec (n := n) vr row col
  refine ⟨check.1.trans ?_,check.2⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,decide_eq_true_iff]
  exact up.repair_flag lib stored day tested.1 tested.2.2.2 (modeOf sel)

end Bag
end GMP.Panels.FrozenChart

/-!
# Correctness and progress of an actual revision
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

theorem handoff (fee : Records.Fees) (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (day : Tour.Realizes G B.activeAt rot rank)
    (seen : Records.tables y₀ = cells h S R)
    (vr : Tour.ReadsRank (Tour.room n m) c₀ (Records.index y₀) rank)
    (up : B.Upper r w) (tested : B.Tested r₃) (sel : ℕ) (old : Twin) :
    let p := Four.Scene.fix (h.quad S true r₃) (trialCut h rank r w sel)
    Posts.Reads Records.revise y₀ (B.ticket r w r₃ sel,old)
      (h.pairAt S r₃ p) (Records.repairCost fee.amend fee.finish (Records.checkCost c₀)) := by
  have eq := B.repair_query seen r w r₃ sel
  have test := B.decide_repair lib stored day vr up tested sel
  have result := Records.revised (old := old) fee.where_amend fee.where_finish eq test
  rw [h.repaired S _ tested.2.2.2,Four.Scene.fix_boolean] at result
  exact result

theorem revision (fee : Records.Fees) (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (day : Tour.Realizes G B.activeAt rot rank)
    (seen : Records.tables y₀ = cells h S R)
    (vr : Tour.ReadsRank (Tour.room n m) c₀ (Records.index y₀) rank)
    (log : h.Logged S accept array) (active : B.pending S rank accept array issue)
    (approved : B.justified S rank accept issue) :
    ∃ (y : Row n m) (x : Twin), issue.2.1 = y.val ∧
      Posts.Reads Records.revise y₀ (issue,Classes.table Tracks.blank array y.val)
        x (Records.repairCost fee.amend fee.finish (Records.checkCost c₀)) ∧
      h.Logged S accept (array.setIfInBounds y.val x) ∧
      freshCount n m (array.setIfInBounds y.val x) < freshCount n m array := by
  obtain ⟨r,w,y,sel,rfl,up,tested,old,new⟩ := B.force_original active approved
  exact ⟨y,_,rfl,B.handoff fee lib stored day seen vr up tested sel _,log.write new,
    h.less_fresh (Four.Scene.fix_ne _ _) (log.fixed y) old⟩

end Bag
end GMP.Panels.FrozenChart
