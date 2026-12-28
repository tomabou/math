import GMP.Cords.Product

/-!
# Selecting one of two columns or their sum
-/

namespace GMP.Cords

open GMP.Queries.Digit (Bit)

open GMP.Cost GMP.Near.Fixed GMP.Rays GMP.Tour GMP.Plugs
open GMP.Queries
open GMP.Queries.Anchor (Tuple tokens Item)
open GMP.Queries.Tracks (Pairs)
open GMP.Shell GMP.Shell.Meta

variable {i j n m L : ℕ} {u v : Couple} {α β : Ticket}
  {p q r : Pairs} {a b : Bool} {pos rot s : ℕ → ℕ} {G : Instance (Fin n) (Fin m)}
  {A : ℕ → Bool}

abbrev Columns := ℕ × ℕ × Pairs × Pairs

def bundle (z : Columns) : Tracks.Rays :=
  (if z.2.1 = 1 then empty z.1 else z.2.2.1,
    if z.2.1 = 0 then empty z.1 else z.2.2.2)

def bundleCode : Formula Bit bundle := by fixed_formula

def fits (n m : ℕ) (p : Pairs) := Anchor.Within 2 p (room n m)

theorem pair_fits (l : fits n m p) (r : fits n m q) :
    Anchor.Within 3 (p,q) (room n m) := by
  intro i hi
  change i ∈ tokens 2 p ++ tokens 2 q at hi
  exact (List.mem_append.mp hi).elim (l i) (r i)

theorem bundle_fits (l : fits n m p) (r : fits n m q) (j : ℕ) :
    Anchor.Within 3 (bundle (n,j,p,q)) (room n m) := by
  apply pair_fits
  · dsimp [bundle]
    split <;> [exact dummy _ _; exact l]
  dsimp [bundle]
  split <;> [exact dummy _ _; exact r]

theorem bundle_touch {x y : Bit} (l : j ≠ 1 → touch pos p q = x)
    (h : j ≠ 0 → touch pos p r = y) (n : ℕ) :
    both pos p (bundle (n,j,q,r)) =
      if j = 0 then x else if j = 1 then y else x+y := by
  rw [bundle,split_columns]
  by_cases z : j = 0
  · subst j
    simp [padded,l]
  by_cases o : j = 1
  · subst j
    simp [padded,h]
  simp [o,z,l o,h z]

def signal (z : ℕ × Bands.Filter × Tracks.Rays) : Tracks.Signal :=
  if z.2.1.1 then (z.2.1.2,empty z.1,empty z.1) else ((0,0),z.2.2)

def signalCode : Formula Bit signal := by fixed_formula

def read (pos : ℕ → ℕ) (filter : Bands.Filter) (q : Tracks.Rays) (u : Tracks.Badge) :=
  if filter.1 then Bands.score u.2.1 filter else both pos u.2.2 q

theorem signal_fits {f : Bands.Filter} {w : Tracks.Rays}
    (l : f.2.1 ≤ GMP.Shell.Meta.numRows n m) (r : f.2.2 ≤ GMP.Shell.Meta.numRows n m)
    (t : Anchor.Within 3 w (room n m)) :
    Tracks.Fits n m (Bounds.length n m) (signal (n,f,w)) := by
  rw [signal]
  split
  · exact ⟨by dsimp [Bounds.length]; omega,by dsimp [Bounds.length]; omega,
      pair_fits (dummy _ _) (dummy _ _)⟩
  exact ⟨by dsimp [Bounds.length]; omega,by dsimp [Bounds.length]; omega,t⟩

theorem answer (l : Tracks.Ledger G) (f : Bands.Filter) (w : Tracks.Rays)
    (u : Tracks.Badge) (k j : ℕ) :
    Classes.gate f.1 j (read (l.pos l.time) f w) u =
      Tracks.Value l (signal (n,f,w)) (k*(2*Tracks.span n)+j) u := by
  rw [Tracks.Value,Tracks.span,Tracks.family_eq,Classes.gate]
  cases g : Classes.family j <;> cases e : f.1
  · simp only [read,signal,e,ite_true,Bool.false_eq_true,ite_false]
    rfl
  · simp only [read,signal,e,ite_true,Bool.false_eq_true,ite_false]
    change 0 = both _ _ (empty _,empty _)
    rw [split_columns,padded,add_zero]
  · simp [signal,e,Tracks.atClass]
  simp only [read,signal,e,ite_true]
  rfl

end GMP.Cords

/-!
# The score of an ordinary row or a private row

Throughout S, a query can be encoded with the original physical
names. This theorem uses the current tour to evaluate those names.
The choice of column and the decision to test a private link are
made once for the whole list.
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

def body (h : FrozenChart G s t k a) (S : Plugs.Store) (b : Bool) (r : Row n m) :=
  Cords.leaves (n,h.ticketList S b r)

noncomputable def raysAt (S : Plugs.Store) (r w : Row n m) (sel : ℕ) :=
  Cords.bundle (n,B.purpose r w sel,body h S false r,body h S false w)

noncomputable def dispatchAt (S : Plugs.Store) (r w : Row n m) (sel : ℕ) (b : Bool) :=
  Cords.signal (n,B.filterAt r w sel b,B.raysAt S r w sel)

noncomputable def assess (S : Plugs.Store) (rank : ℕ → ℕ) (r w : Row n m) (sel : ℕ) (b : Bool) :=
  Cords.read rank (B.filterAt r w sel b) (B.raysAt S r w sel)

theorem body_fits (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (on : B.sense false r) (b : Bool) (shape : b = false → 0 < h.rank r) :
    Cords.fits n m (body h S b r) :=
  four_inside (B.admit_list lib stored on b shape).bound

namespace Inquiry

variable {B} (msg : B.Inquiry false D₁ r w sel ban)
  (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
  (showing : Tour.Realizes G B.activeAt rot rank)

include msg lib stored

theorem dispatch_size (b : Bool) :
    Tracks.Fits n m (Bounds.length n m) (B.dispatchAt S r w sel b) := by
  obtain ⟨l,r⟩ := msg.budget b
  exact signal_fits l r (bundle_fits (B.body_fits lib stored msg.first false (fun _ => msg.high))
    (B.body_fits lib stored msg.second false (fun _ => msg.same ▸ msg.high)) _)

include showing

theorem contact_score (valid : Posts.Permitted D₁ ban r₃)
    (level : h.rank r = h.rank r₃+1) (side : h.suspended r₃ = b)
    (real : (B.filterAt r w sel b).1 = false) :
    Cords.both rank (body h S true r₃) (B.raysAt S r w sel) =
      B.wanted false D₁ r w sel r₃ := by
  obtain ⟨plain,left,right⟩ := msg.passage valid level side real
  have low := B.kept_at msg.refines valid.1
  have second := msg.same.symm.trans level
  have l (on : B.purpose r w sel ≠ 1) :=
    B.touch_material lib stored showing msg.first low level plain (left on).1 (left on).2
  have z (on : B.purpose r w sel ≠ 0) :=
    B.touch_material lib stored showing msg.second low second plain (right on).1 (right on).2
  rw [raysAt,body,body,body,bundle_touch l z,wanted,Dispatch.Lookup.column]
  split_ifs <;> rfl

theorem evaluation (valid : Posts.Permitted D₁ ban r₃)
    (level : h.rank r = h.rank r₃+1) (side : h.suspended r₃ = b) {x : Tracks.Badge}
    (shell : x.2.1 = h.crest r₃) (permanent : x.2.2 = body h S true r₃) :
    B.assess S rank r w sel b x = B.wanted false D₁ r w sel r₃ := by
  rw [assess,Cords.read,shell,permanent]
  split
  · next yes => exact (msg.private_hit valid level side yes).symm
  next no => exact msg.contact_score lib stored showing valid level side (Bool.eq_false_iff.mpr no)

end Inquiry

end Bag
end GMP.Panels.FrozenChart
