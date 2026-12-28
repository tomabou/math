import GMP.Cords.Tickets
import GMP.Queries.Tracks.Issued

/-!
# Symmetry of the four comparisons at opposite sides

The strict comparison can always put the row argument first.
Different physical names have disjoint tokens and ranks. Swapping
the order complements four bits, whose sum is unchanged. A missing
name uses the marker twice and has zero contribution on either side.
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

def span (z : ℕ × Ticket) : Chord :=
  if z.2.2 = 0 then (z.1,z.1) else Rays.endpoints z

def spanCode : Formula Bit span := by fixed_formula [Rays.arcCode]

def leaves (z : ℕ × Couple) : Pairs :=
  (span (z.1,z.2.1),span (z.1,z.2.2))

def leavesCode : Formula Bit leaves := by fixed_formula [spanCode]

def values (f : ℕ → ℕ) (c : Chord) := (f c.1,f c.2)

theorem inside (a : Allowed n m α) : (span (n,α)).1 < room n m ∧ (span (n,α)).2 < room n m := by
  unfold span
  split
  · simp [room]
    omega
  exact Rays.bounds a

theorem four_inside (a : bounded n m u) : Anchor.Within 2 (leaves (n,u)) (room n m) := by
  obtain ⟨e,f⟩ := inside a.1
  obtain ⟨g,h⟩ := inside a.2
  change ∀ j ∈ [(span (n,u.1)).1,(span (n,u.1)).2,
    (span (n,u.2)).1,(span (n,u.2)).2], j < room n m
  simp [e,f,g,h]

theorem zero_left (x : ℕ) (y : Chord) :
    Rays.crossing ((x,x),y) = 0 := by
  simp [Rays.crossing,CharTwo.add_self_eq_zero]

theorem zero_right (x : Chord) (y : ℕ) :
    Rays.crossing (x,(y,y)) = 0 := by
  simp [Rays.crossing,CharTwo.add_self_eq_zero]

theorem complementary (ne : i ≠ j) :
    Tour.cmp false i j = Tour.cmp false j i + 1 := by
  rcases ne.lt_or_gt with e|e
  · simp [Tour.cmp,e,e.asymm]
  simp [Tour.cmp,e,e.asymm,CharTwo.add_self_eq_zero]

theorem reverse {x y : Chord} (a : x.1 ≠ y.1) (b : x.2 ≠ y.1)
    (c : x.1 ≠ y.2) (d : x.2 ≠ y.2) :
    Rays.crossing (x,y) = Rays.crossing (y,x) := by
  rw [Rays.crossing,Rays.crossing]
  dsimp only
  rw [complementary a,complementary b,complementary c,complementary d,
    add_add_add_comm (Tour.cmp false y.1 x.1) 1 (Tour.cmp false y.1 x.2),
    add_add_add_comm (Tour.cmp false y.2 x.1) 1 (Tour.cmp false y.2 x.2),
    CharTwo.add_self_eq_zero,add_zero,add_zero,add_add_add_comm]

theorem exchanged (showing : Realizes G A rot pos) (a : i < 2*m+n)
    (b : j < 2*m+n) (ne : i ≠ j) :
    Rays.crossing (values pos (span (n,(false,i+1))),values pos (span (n,(true,j+1)))) =
    Rays.crossing (values pos (span (n,(true,j+1))),values pos (span (n,(false,i+1)))) := by
  have diff (x y : Bool) : pos (arc (n+1) i x) ≠ pos (arc (n+1) j y) :=
    fun eq => ne (arc_inj.mp (showing.ordered.inj _ (arc_lt _ a _) _ (arc_lt _ b _) eq)).1
  exact reverse (diff false false) (diff true false) (diff false true) (diff true true)

theorem scalar (showing : Realizes G A rot pos) (a : Allowed n m α) (b : Allowed n m β)
    (opposite : α.1 ≠ β.1) (apart : α.2 = β.2 → α.2 = 0) :
    Rays.crossing (values pos (span (n,α)),values pos (span (n,β))) =
      Rays.contact (imprint pos n α,imprint pos n β) := by
  obtain ⟨x,_|i⟩ := α
  · rw [Rays.absent_left]
    exact zero_left _ _
  obtain ⟨y,_|j⟩ := β
  · rw [Rays.symmetry,Rays.absent_left]
    exact zero_right _ _
  have ne : i ≠ j := fun eq =>
    Nat.succ_ne_zero i (apart (congrArg Nat.succ eq))
  have e : i < 2*m+n := a
  have f : j < 2*m+n := b
  cases x <;> cases y
  · exact (opposite rfl).elim
  · exact exchanged showing e f ne
  · rfl
  exact (opposite rfl).elim

end GMP.Cords

/-!
# Twelve tokens of a physical comparison

Four row tokens and eight column tokens suffice. The proof is
bilinear over the binary field and allows repeated tokens.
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

open Channels

def touch (pos : ℕ → ℕ) (x y : Pairs) :=
  contacts ((tokens 2 x).map pos) ((tokens 2 y).map pos)

def both (pos : ℕ → ℕ) (x : Pairs) (y : Tracks.Rays) :=
  contacts ((tokens 2 x).map pos) ((tokens 3 y).map pos)

theorem split_columns (pos : ℕ → ℕ) (p q r : Pairs) :
    both pos p (q,r) = touch pos p q + touch pos p r := by
  change contacts ((tokens 2 p).map pos) ((tokens 2 q ++ tokens 2 r).map pos) = _
  simp only [touch,contacts,Tour.query,List.map_append,List.sum_append]

theorem split_edges (x y : Pairs) :
    touch pos x y =
      (Rays.crossing (values pos x.1,values pos y.1) +
        Rays.crossing (values pos x.2,values pos y.1)) +
      (Rays.crossing (values pos x.1,values pos y.2) +
        Rays.crossing (values pos x.2,values pos y.2)) := by
  change contacts [pos x.1.1,pos x.1.2,pos x.2.1,pos x.2.2]
    [pos y.1.1,pos y.1.2,pos y.2.1,pos y.2.2] = _
  simp only [contacts,Tour.query,Tour.test,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,id,values,Rays.crossing]
  ac_rfl

def empty (n : ℕ) : Pairs := ((n,n),n,n)

theorem padded (n : ℕ) : touch pos p (empty n) = 0 := by
  rw [split_edges]
  simp only [empty,values,zero_right,add_zero]

theorem blank (n : ℕ) : touch pos (empty n) p = 0 := by
  rw [split_edges]
  simp only [empty,values,zero_left,add_zero]

theorem dummy (n m : ℕ) : Anchor.Within 2 (empty n) (room n m) := by
  change ∀ x ∈ [n,n,n,n], x < room n m
  simp [room]
  omega

end GMP.Cords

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

theorem clash (l : B.Labels α) (s : B.Labels β) (opposite : α.1 ≠ β.1)
    (eq : α.2 = β.2) : α.2 = 0 := by
  rcases l.correct with z|⟨x,f,_,p⟩
  · exact z
  rcases s.correct with z|⟨y,g,_,q⟩
  · exact eq.trans z
  obtain rfl : x = y := by
    have own := congrArg (Names.decode n m) (f.trans (eq.trans g.symm))
    simpa only [decode_num] using own
  exact (opposite (p.symm.trans q)).elim

theorem touch_product (showing : Tour.Realizes G B.activeAt rot rank)
    (l : B.Carries u₁ C) (s : B.Carries u₂ E)
    (side : Cords.Uniform u₁ b) (opposite : Cords.Uniform u₂ (!b)) :
    Cords.touch rank (Cords.leaves (n,u₂)) (Cords.leaves (n,u₁)) =
      C ⬝ᵥ B.current *ᵥ E := by
  have op {x y : Bool} (r : x = !b) (s : y = b) : x ≠ y := by
    rw [r,s]
    exact Bool.not_ne_self _
  have test {x y : Ticket} (a : B.Labels x) (c : B.Labels y) (r : x.1 = !b) (s : y.1 = b) :
      Rays.crossing (values rank (Cords.span (n,x)),values rank (Cords.span (n,y))) =
        Rays.contact (imprint rank n y,imprint rank n x) :=
    (Cords.scalar showing (B.ticket_bound a) (B.ticket_bound c) (op r s)
      (B.clash a c (op r s))).trans (Rays.symmetry _ _)
  rw [← B.stamped_product showing l s,Cords.split_edges]
  simp only [Cords.leaves,test s.left l.left opposite.1 side.1,
    test s.right l.left opposite.2 side.1,test s.left l.right opposite.1 side.2,
    test s.right l.right opposite.2 side.2,Rays.inner,images,total,Rays.plus]

theorem touch_material (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (showing : Tour.Realizes G B.activeAt rot rank)
    (l : B.sense false r) (s : B.sense false w) (level : h.rank r = h.rank w+1)
    (plain : h.suspended w = false) (free : ¬B.Latched r) (far : h.Apart r w) :
    Cords.touch rank (Cords.leaves (n,h.ticketList S true w))
      (Cords.leaves (n,h.ticketList S false r)) = (B.view false).virtual.A r w := by
  rw [B.material lib l s level plain free far]
  have op : (!(decide (h.rank r % 2 = 0))) = decide (h.rank w % 2 = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    omega
  exact B.touch_product showing (B.admit_list lib stored l false (by omega))
    (B.admit_list lib stored s true (by simp)) (h.list_side S false r)
      (by rw [op]; exact h.list_side S true w)

end Bag
end GMP.Panels.FrozenChart
