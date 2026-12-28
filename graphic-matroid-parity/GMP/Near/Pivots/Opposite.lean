import GMP.Near.Pivots.Score

/-! # The physical labels satisfy the geometric domain restrictions -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open GMP.Plugs GMP.Queries GMP.Cost
open GMP.Near.Pivots (Line Token Origin Bundle)


variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {e f : h.Badge} {L : Library} {rot : ℕ → ℕ}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {u v : Plugs.Units} {ε b : Bool} {r : Row n m} {x y : Token}
  {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}

attribute [local irreducible] FrozenChart.pack

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

variable {v₁ v₂ : Axis.Face} {s₁ s₂ : Tilt} {c₁ c₂ : Column h.Badge} {ρ : ℕ}

open GMP.Rays
variable {R : Array Tree.Row} {α : Ticket} {ω : Couple}


namespace InitialRank
theorem point (basis : Tree.Chart G s R) (book : h.emptyBag.Labels α)
    (side : α.1 = true) : Near.Contact.Point n m R α.2 := by
  rcases book.correct with eq | ⟨x,eq,_,live⟩
  · exact Or.inl eq
  refine .inr ⟨h.emptyBag.ticket_bound book,?_⟩
  rw [← eq,Bag.chart_side (h := h) basis]
  have q := live.trans side
  simpa [Bag.basisFlag,Bag.free,h.empty_proposal,h.empty_spent] using q

def takeTwo (ω : Couple) : Near.Contact.Pair := (ω.1.2,ω.2.2)

theorem points (basis : Tree.Chart G s R) {C} (book : h.emptyBag.Carries ω C)
    (side : Cords.Uniform ω true) : Near.Contact.PointsOK n m R (takeTwo ω) :=
  ⟨point basis book.left side.1,point basis book.right side.2⟩

theorem way {B : h.Bag} (book : B.Labels α) :
    Near.Contact.Way n m (Cords.span (n,α)) :=
  Cords.inside (B.ticket_bound book)

theorem roads {B : h.Bag} {C} (book : B.Carries ω C) :
    Near.Contact.Fits n m (Cords.leaves (n,ω)) :=
  ⟨way book.left,way book.right⟩

theorem aligned (n : ℕ) (side : Cords.Uniform ω true) :
    Cords.leaves (n,ω) = Near.Contact.edgeWords n (takeTwo ω) := by
  rcases ω with ⟨⟨u,i⟩,v,j⟩
  change u = true ∧ v = true at side
  obtain ⟨rfl,rfl⟩ := side
  rfl

end InitialRank

theorem Shown.carries (data : Shown b e v₁) (lib : Valid h L)
    (ready : h.allocatedRow e.row) (level : h.rank e.row = d)
    (up : b = false → 0 < d) :
    h.emptyBag.Carries (Cords.sign (decide (d%2=0),v₁.2)) (h.stencil (h.socket b e)) := by
  subst d
  exact first_couple lib ready up data.units

end GMP.Panels.FrozenChart

/-!
# Converting a lower position to a physical geometric row

The conversion is independent of the current selection and can be
performed once, before any updates.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open GMP.Plugs GMP.Queries GMP.Cost
open GMP.Near.Pivots (Line Token Origin Bundle)


variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {e f : h.Badge} {L : Library} {rot : ℕ → ℕ}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {u v : Plugs.Units} {ε b : Bool} {r : Row n m} {x y : Token}
  {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}

attribute [local irreducible] FrozenChart.pack

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

variable {v₁ v₂ : Axis.Face} {s₁ s₂ : Tilt} {c₁ c₂ : Column h.Badge} {ρ : ℕ}

open GMP.Rays
variable {R : Array Tree.Row} {α : Ticket} {ω : Couple}

namespace InitialRank

open GMP.Near GMP.Near.Fixed



def pairCode : Formula Bit takeTwo := by fixed_formula

def face (z : ℕ × ℕ × Units) : Near.Contact.Label :=
  let w := Cords.sign (decide (z.2.1%2 = 0),z.2.2)
  (z.2.1,takeTwo w,Cords.leaves (z.1,w))

def faceCode : Formula Bit face := by
  fixed_formula [pairCode,Cords.signCode,Cords.leavesCode]

def forward (d : ℕ) := decide (d%2 = 0)
def words (n : ℕ) (b : Bool) (l : Near.Contact.Label) :=
  if b then Near.Contact.edgeWords n l.2.1 else l.2.2

theorem words_face (n d : ℕ) (w : Units) :
    words n (forward d) (face (n,d,w)) = lowerWords n d w := by
  unfold words
  split
  next yes =>
    exact (aligned n (by rw [← yes]; exact Cords.same _ _)).symm
  rfl

theorem read_rank {x : Near.Contact.Terrain} (hn : x.1.1.1 = n) (hp : x.2.2 = P)
    (w : Units) : Near.Contact.rowRanks (forward d) (x,face (n,d,w)) = baseRanks P n d w := by
  unfold Near.Contact.rowRanks
  rw [hn,hp]
  unfold baseRanks
  rw [← words_face]
  unfold words
  split <;> rfl

theorem listed (basis : Tree.Chart G s R) (lib : Trail.Valid h L)
    (data : Shown true e v₁) (ready : h.allocatedRow e.row)
    (level : h.rank e.row = d) (hd : d < k+1) :
    Near.Contact.Listed (forward d) n m (k+1) R (face (n,d,v₁.2)) := by
  have book := data.carries lib ready level (by simp)
  refine ⟨hd,?_⟩
  split
  next yes =>
    exact points basis book (by rw [← yes]; exact Cords.same _ _)
  exact roads book

end InitialRank
end GMP.Panels.FrozenChart

/-! # Raw alpha when a row consists of two points -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open GMP.Plugs GMP.Queries GMP.Cost
open GMP.Near.Pivots (Line Token Origin Bundle)


variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {e f : h.Badge} {L : Library} {rot : ℕ → ℕ}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {u v : Plugs.Units} {ε b : Bool} {r : Row n m} {x y : Token}
  {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}

attribute [local irreducible] FrozenChart.pack

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

variable {v₁ v₂ : Axis.Face} {s₁ s₂ : Tilt} {c₁ c₂ : Column h.Badge} {ρ : ℕ}

open GMP.Rays
variable {R : Array Tree.Row} {α : Ticket} {ω : Couple}

namespace InitialRank

open GMP.Near GMP.Near.Fixed



def term (z : ℕ × ℕ × Tilt) :=
  if z.2.2.1 then
    let w := Cords.sign (decide ((z.2.1+1)%2 = 0),z.2.2.2.2)
    Cords.leaves (z.1,w)
  else ((z.1,z.1),z.1,z.1)

def termCode : Formula Bit term := by
  fixed_formula [Cords.signCode,Cords.leavesCode]

def direct (z : ℕ × ℕ × Tilt × Tilt) : Near.Contact.Request :=
  (z.2.1,(0,0),term (z.1,z.2.1,z.2.2.1),term (z.1,z.2.1,z.2.2.2))

def directCode : Formula Bit direct := by fixed_formula [termCode]

theorem fits (lib : Trail.Valid h L) (a₁ : Sending B ε d c₁ s₁) :
    Near.Contact.Fits n m (upperWords n d s₁) := by
  unfold upperWords
  split
  next yes =>
    have q := a₁.2 (a₁.1.symm.trans yes)
    exact roads (q.toShown.carries lib (B.known q.live) q.grade (by omega))
  exact Near.Contact.empty_fits _ _

theorem offered (lib : Trail.Valid h L) (a₁ : Sending B ε d c₁ s₁)
    (a₂ : Sending B ε d c₂ s₂) (hd : d < k+1) :
    Near.Contact.Offered true n m (k+1) R (direct (n,d,s₁,s₂)) :=
  ⟨hd,fits lib a₁,fits lib a₂⟩

theorem raw_eq (b : Bool) (r : Radix.Key) (z : Short.Columns) :
    Replay.flag (Short.rawBit b r z) = Short.raw b r z :=
  (by decide : ∀ x : Bit, Replay.flag (decide (x=1)) = x) _

theorem direct_eq {a : Near.Contact.Terrain} (hp : a.2.2 = P) (v : Units) (s₁ s₂ : Tilt)
    (sheet : Replay.Sheet) :
    Replay.flag (Short.rawBit false (baseRanks P n d v)
        (Near.Contact.columnRanks true (a,direct (n,d,s₁,s₂)))) +
      Replay.bonus sheet (baseRanks P n d v) 0 = initialPair P n d v s₁ s₂ := by
  rw [raw_eq,Near.Contact.columnRanks,ite_eq_left rfl,hp,Replay.bonus,ite_eq_left rfl,add_zero]
  rfl

end InitialRank
end GMP.Panels.FrozenChart

/-! # Point columns and path rows have disjoint permanent tokens -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open GMP.Plugs GMP.Queries GMP.Cost
open GMP.Near.Pivots (Line Token Origin Bundle)


variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {e f : h.Badge} {L : Library} {rot : ℕ → ℕ}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {u v : Plugs.Units} {ε b : Bool} {r : Row n m} {x y : Token}
  {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}

attribute [local irreducible] FrozenChart.pack

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

variable {v₁ v₂ : Axis.Face} {s₁ s₂ : Tilt} {c₁ c₂ : Column h.Badge} {ρ : ℕ}

open GMP.Rays
variable {R : Array Tree.Row} {α : Ticket} {ω : Couple}

namespace InitialRank

open GMP.Near GMP.Near.Fixed



theorem distinct (n : ℕ) {i j : ℕ} (hi : i ≠ 0) (ne : i ≠ j) :
    Near.Contact.Disjoint (Near.Contact.token n i) (Cords.span (n,false,j)) := by
  by_cases hj : j = 0
  · simp [Near.Contact.Disjoint,Near.Contact.token,Cords.span,Rays.endpoints,Tour.arc,hi,hj]
    omega
  simp [Near.Contact.Disjoint,Near.Contact.token,Cords.span,Rays.endpoints,Tour.arc,hi,hj]
  omega

theorem one {i : ℕ} (a : B.Labels (true,i)) (z : B.Labels α) (side : α.1 = false) :
    i = 0 ∨ Near.Contact.Disjoint (Near.Contact.token n i) (Cords.span (n,α)) := by
  by_cases e : i = 0
  · exact .inl e
  obtain ⟨r,j⟩ := α
  change r = false at side
  subst r
  exact .inr (distinct n e (fun eq => e (B.clash a z Bool.false_ne_true.symm eq)))

theorem separated {q : Near.Contact.Pair} (a : B.Labels (true,q.1)) (b : B.Labels (true,q.2))
    {C} (paths : B.Carries ω C) (side : Cords.Uniform ω false) :
    Near.Contact.Apart n q (Cords.leaves (n,ω)) := by
  intro i hi j hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact one a paths.left side.1
  · exact one a paths.right side.2
  · exact one b paths.left side.1
  exact one b paths.right side.2

theorem away {q : Near.Contact.Pair} (lib : Trail.Valid h L)
    (data : Shown true e v₁) (ready : h.allocatedRow e.row)
    (level : h.rank e.row = d) (odd : forward d = false)
    (a₁ : h.emptyBag.Labels (true,q.1)) (a₂ : h.emptyBag.Labels (true,q.2)) :
    Near.Contact.Apart n q (lowerWords n d v₁.2) := by
  have c := data.carries lib ready level (by simp)
  exact separated a₁ a₂ c (by rw [← odd]; exact Cords.same _ _)

end InitialRank
end GMP.Panels.FrozenChart
