import GMP.Panels.Thick.Products

/-!
# Enumerating current original positions from the itinerary

Each block of the tape contains two source rows, two slots per
positive interior layer and one middle slot. Exactly one slot of
each used group represents its current exposed head.
-/

namespace GMP.Panels.Thick.Census

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}


abbrev Tick (k : ℕ) := Fin 2 ⊕ Scene.Day.Cell k

def place : Tick k → ℕ
  | .inl b => b.val
  | .inr (.inl (b,d)) => 2*(d.val+1)+b.val
  | .inr (.inr _) => 2*(k+1)

def stride (k : ℕ) := 2*k+3

theorem inside (e : Tick k) : place e < stride k := by
  rcases e with b|⟨b,d⟩|u <;> simp only [place,stride] <;> omega

theorem distinct : Function.Injective (@place k) := by
  rintro (b|⟨c,i⟩|⟨⟩) (d|⟨e,j⟩|⟨⟩) eq <;>
    simp only [place,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at eq ⊢ <;>
    first | rfl | omega

theorem all (h : i < stride k) : ∃ q : Tick k, place q = i := by
  unfold stride at h
  by_cases l : i < 2
  · exact ⟨.inl ⟨i,l⟩,rfl⟩
  by_cases e : 2*(k+1) = i
  · exact ⟨.inr (.inr ()),e⟩
  exact ⟨.inr (.inl (⟨i%2,by omega⟩,⟨i/2-1,by omega⟩)),by simp only [place];omega⟩

def access (k : ℕ) (t : Axis.Tape) (j i : ℕ) :=
  if i = 2*(k+1) then (Axis.lookup (t,k+1,j,k)).1.2.1
  else let r := (Axis.lookup (t,k+1,j,i/2)).2
       if i%2 = 0 then r.1.1 else r.2.1

def read (k : ℕ) (t : Axis.Tape) (p : ℕ) := access k t (p / stride k) (p % stride k)

def row (Z : Positions (Row n m)) : Tick k → Row n m
  | .inl b => rowOf Z b 0
  | .inr i => pick Z i

theorem at_place (rec : T.Recorded B.days A) (day : j < B.days) (e : Tick k) :
    read k A (j*stride k + place e) = (row (T.rows j) e).val := by
  have hi := inside e
  have pos : 0 < stride k := by omega
  rw [read,Nat.mul_comm j,Nat.mul_add_div pos,Nat.div_eq_of_lt hi,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  rcases e with b|⟨b,d⟩|⟨⟩
  · have eq := ((rec.exactAt _ day 0 (Nat.succ_pos _)).bottom b).1
    rw [access,place,ite_eq_right (by omega)]
    fin_cases b <;> simpa [row,Axis.atSide] using eq
  · have eq := ((rec.exactAt _ day (d.val+1) (by omega)).bottom b).1
    rw [access,place,ite_eq_right (by omega),show (2*(d.val+1)+b.val)/2=d.val+1 by omega,
      show (2*(d.val+1)+b.val)%2=b.val by omega]
    fin_cases b <;> simpa [row,Scene.Day.pick,stepOf,Axis.atSide] using eq
  have eq := ((rec.exactAt _ day k (by omega)).top 1).1
  exact Eq.trans (by rw [access,place,ite_eq_left rfl])
    (show (Axis.lookup (A,k+1,j,k)).1.2.1 = _ from eq)

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}


abbrev Stamp (h : FrozenChart G s t k a) := Fin n ⊕ h.Group × ℕ

def valid (B : h.Bag) : Stamp h → Prop
  | .inl z => z ∈ B.spent
  | .inr (g,u) => 0 < u ∧ u ≤ B.count g

def markOf (h : FrozenChart G s t k a) : h.Tile → Stamp h
  | .inl z => .inl z.val
  | .inr v => .inr (v.group,v.step)

def Marked (h : FrozenChart G s t k a) (i : ℕ) (u : Stamp h) :=
  ∃ r : Row n m, i = r.val ∧ ∃ v, h.unpack r = some v ∧ markOf h v = u

theorem Marked.unique {u v : Stamp h} (l : Marked h i u) (r : Marked h i v) : u = v := by
  obtain ⟨a,rfl,x,mx,rfl⟩ := l
  obtain ⟨b,eq,y,my,rfl⟩ := r
  obtain rfl : a = b := Fin.ext eq
  exact congrArg _ (Option.some.inj (mx.symm.trans my))

variable {Y : (B.view true).Day Z} {u v : Stamp h}

noncomputable def choose (Y : (B.view true).Day Z) : Tick k → h.Tile
  | .inl b => .inl (Y.sheet.origin b)
  | .inr p => .inr (Y.sheet.slot p)

noncomputable def name (Y : (B.view true).Day Z) (p : Tick k) := markOf h (choose Y p)

theorem hit (Y : (B.view true).Day Z) (p : Tick k) :
    Marked h (row Z p).val (name Y p) := by
  refine ⟨_,rfl,choose Y p,?_,rfl⟩
  rcases p with b|v
  · exact Y.source_read b
  exact Y.pick_read v

theorem exclusive (Y : (B.view true).Day Z) : Function.Injective (name Y) := by
  have good := Y.relabel.1
  rintro (i|i) (j|j) eq
  · exact congrArg Sum.inl (good.root (Subtype.ext (Sum.inl.inj eq)))
  · cases eq
  · cases eq
  have same := Sum.inr.inj eq
  exact congrArg Sum.inr (good.occupied (congrArg Prod.fst same) (congrArg Prod.snd same))

theorem next (Y : (B.view true).Day Z) (u : Stamp h) :
    valid (B.next Y) u ↔ valid B u ∨ ∃ p, name Y p = u := by
  rcases u with z|⟨g,d⟩
  · have e : (B.next Y).spent = B.spent ∪ Y.sheet.spent := B.spent_next Y.relabel.1
    rw [valid,e,mem_union,Sheet.spent_iff]
    constructor
    · exact Or.imp id (fun ⟨p,eq⟩ => ⟨.inl p,congrArg _ eq⟩)
    rintro (old | ⟨p|p,eq⟩)
    · exact .inl old
    · exact .inr ⟨p,Sum.inl.inj eq⟩
    cases eq
  have a : (∃ p, name Y p = .inr (g,d)) ↔
      B.count g < d ∧ d ≤ (B.next Y).count g := by
    refine Iff.trans ?_ (B.interval Y.relabel.1 (g := g) (i := d))
    constructor
    · rintro ⟨p|p,eq⟩
      · cases eq
      exact ⟨p,congrArg Prod.fst (Sum.inr.inj eq),congrArg Prod.snd (Sum.inr.inj eq)⟩
    rintro ⟨p,x,y⟩
    exact ⟨.inr p,congrArg Sum.inr (Prod.ext x y)⟩
  rw [a,valid,valid]
  have : B.count g ≤ (B.next Y).count g := B.count_mono Y.relabel.1 _
  omega

theorem unused (Y : (B.view true).Day Z) (p : Tick k) : ¬ valid B (name Y p) := by
  rcases p with p|p
  · exact (mem_sdiff.mp (B.origin_fresh Y.relabel.1 p)).2
  exact fun e => (B.slot_lower Y.relabel.1 p).not_ge e.2

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}


structure Grid (B : h.Bag) (j : ℕ) (a : Axis.Tape) : Prop where
  covers : ∀ i < j * stride k, ∃ z, valid B z ∧ Marked h (read k a i) z
  exact : ∀ z, valid B z → ∃! i, i < j * stride k ∧ Marked h (read k a i) z

theorem empty (h : FrozenChart G s t k a) (A : Axis.Tape) : Grid h.emptyBag 0 A := by
  constructor
  · simp
  rintro (z|⟨g,i⟩) m
  · simp only [valid,h.empty_spent,notMem_empty] at m
  rw [valid,h.empty_count] at m
  omega

theorem extend (rec : T.Recorded B.days A) (day : j < B.days)
    (Y : (D.view true).Day (T.rows j)) (old : Grid D j A) : Grid (D.next Y) (j+1) A := by
  let N := j*stride k
  have split (p : ℕ) (hp : N ≤ p) (lt : p < (j+1)*stride k) :
      ∃ v : Tick k, p = N + place v := by
    rw [Nat.add_mul,one_mul] at lt
    obtain ⟨v,e⟩ := all (show p-N < stride k by omega)
    exact ⟨v,by rw [e,Nat.add_sub_of_le hp]⟩
  have found (v : Tick k) : Marked h (read k A (N + place v)) (name Y v) := by
    rw [at_place rec day]; exact hit Y _
  have occupied (p : ℕ) (hp : p < N) (z) (mz : Marked h (read k A p) z) :
      valid D z := by
    obtain ⟨u,ok,atU⟩ := old.covers p hp
    exact atU.unique mz ▸ ok
  constructor
  · intro p hp
    by_cases lt : p < N
    · obtain ⟨u,m,v⟩ := old.covers p lt
      exact ⟨u,(Census.next Y u).mpr (.inl m),v⟩
    obtain ⟨v,rfl⟩ := split p (le_of_not_gt lt) hp
    exact ⟨_,(Census.next Y _).mpr (.inr ⟨v,rfl⟩),found v⟩
  intro z hz
  have step : (j+1)*stride k = N + stride k := by rw [Nat.succ_mul]
  rcases (Census.next Y z).mp hz with before|⟨v,rfl⟩
  · obtain ⟨i,⟨lt,seat⟩,unique⟩ := old.exact z before
    refine ⟨i,⟨lt.trans_le (by rw [step]; exact Nat.le_add_right _ _),seat⟩,?_⟩
    rintro p ⟨hp,m⟩
    by_cases low : p < N
    · exact unique p ⟨low,m⟩
    obtain ⟨v,rfl⟩ := split p (le_of_not_gt low) hp
    exact (unused Y v ((m.unique (found v)) ▸ before)).elim
  refine ⟨N+place v,⟨by rw [step]; exact Nat.add_lt_add_left (inside v) _,found v⟩,?_⟩
  rintro p ⟨hp,m⟩
  by_cases low : p < N
  · exact (unused Y v (occupied p low _ m)).elim
  obtain ⟨w,rfl⟩ := split p (le_of_not_gt low) hp
  rw [exclusive Y ((found w).unique m)]

theorem survey (hist : T.Travels true B ℓ) (rec : T.Recorded B.days A) :
    Grid B B.days A := by
  have acc (j : ℕ) (bound : j ≤ ℓ.time) : Grid (T.spot j) j A := by
    induction j with
    | zero => rw [hist.start]; exact empty _ _
    | succ j ih =>
      obtain ⟨Y,eq⟩ := hist.step j bound
      rw [eq]
      exact extend rec ((show j < ℓ.time from bound).trans_eq hist.time) Y
        (ih (Nat.le_of_succ_le bound))
  have data := acc ℓ.time le_rfl
  rwa [hist.stop,hist.time] at data

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}


variable {e₁ e₂ : Stamp h}

open Face.Stair

noncomputable def share (B : h.Bag) : Stamp h → Finset (Node n m)
  | .inl z => {unitRow m (2*m+n) z}
  | .inr (g,i) => if i = B.count g then h.original (part h.group B.proposal g) else ∅

theorem together {p : Fin m} :
    Sum.inl (p,b) ∈ share B (.inr (g,i)) ↔
      i = B.count g ∧ p ∈ B.proposal ∧ h.group p = g := by
  by_cases eq : i = B.count g
  · simp [share,eq,h.original_real,Face.Stair.part,Face.Stair.block]
  simp [share,eq]

theorem share_parts (B : h.Bag) (g : h.Group) (i : ℕ) (x : Node n m) :
    x ∈ share B (.inr (g,i)) ↔
      ∃ p ∈ B.proposal, h.group p = g ∧ i = B.count g ∧ ∃ b, x = .inl (p,b) := by
  constructor
  · rw [share]
    split
    · rename_i eq
      intro mx
      obtain ⟨p,mem,b,rfl⟩ := h.original_iff.mp mx
      simp only [Face.Stair.part,Face.Stair.block,mem_inter,mem_filter,mem_univ,true_and] at mem
      exact ⟨p,mem.1,mem.2,eq,b,rfl⟩
    simp
  rintro ⟨p,mp,a,b,c,rfl⟩
  exact together.mpr ⟨b,mp,a⟩

theorem share_subset (use : valid B e₁) : share B e₁ ⊆ B.U := by
  intro x mx
  rcases e₁ with z|⟨g,i⟩
  · obtain rfl := mem_singleton.mp mx
    exact mem_union.mpr (.inr (mem_image.mpr ⟨z,use,rfl⟩))
  obtain ⟨p,mp,_,_,b,rfl⟩ := (share_parts _ _ _ _).mp mx
  exact mem_union.mpr (.inl (h.original_real.mpr mp))

theorem sole (l : x ∈ share B e₁) (r : x ∈ share B e₂) : e₁ = e₂ := by
  rcases e₁ with z|⟨g,i⟩ <;> rcases e₂ with w|⟨f,j⟩
  · obtain rfl := mem_singleton.mp l
    simpa [share,unitRow] using r
  · obtain ⟨p,_,_,_,b,rfl⟩ := (share_parts _ _ _ _).mp r
    cases mem_singleton.mp l
  · obtain ⟨p,_,_,_,b,rfl⟩ := (share_parts _ _ _ _).mp l
    cases mem_singleton.mp r
  obtain ⟨p,_,rfl,rfl,b,rfl⟩ := (share_parts _ _ _ _).mp l
  obtain ⟨rfl,_,rfl⟩ := together.mp r
  rfl

theorem participates {p : Fin m} (mem : p ∈ B.proposal) :
    0 < B.count (h.group p) := by
  rw [B.count_at]
  exact card_pos.mpr ⟨p,by simp [Face.Stair.part,Face.Stair.block,mem]⟩

theorem assigned (mem : x ∈ B.U) : ∃ u, valid B u ∧ x ∈ share B u := by
  rcases mem_union.mp mem with a|b
  · obtain ⟨p,mp,c,rfl⟩ := h.original_iff.mp a
    exact ⟨.inr (h.group p,B.count (h.group p)),⟨participates mp,le_rfl⟩,
      together.mpr ⟨rfl,mp,rfl⟩⟩
  obtain ⟨z,mz,rfl⟩ := mem_image.mp b
  exact ⟨.inl z,mz,mem_singleton.mpr rfl⟩

theorem amount (B : h.Bag) : B.U.card ≤ 4*(B.days*(k+1)) := by
  have card : (h.original B.proposal).card ≤ B.proposal.card + B.proposal.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  refine (card_union_le _ _).trans ((Nat.add_le_add card card_image_le).trans ?_)
  rw [B.length,B.cost]; exact le_of_eq (by ring)

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}


variable {c : Stamp h} {v : Entry} {Z₁ : List Entry} {busy : 0 < B.count (.inl J)}

noncomputable def latest (B : h.Bag) (J : h.Peak) : Stamp h := .inr (.inl J,B.count (.inl J))
def reports (B : h.Bag) (J : h.Peak) (j : 0 < B.count (.inl J)) (v : Entry) :=
  Tells h J.val B.proposal (B.anchor J j) (B.count (.inl J)) v
def proper (B : h.Bag) (v : Entry) :=
  v = Offering.blank v.1 ∨ ∃ J j, reports B J j v

def Missing (B : h.Bag) (J : h.Peak) (busy : 0 < B.count (.inl J)) (Z : List Entry) :=
  ∀ {j f}, Site h J.val (B.anchor J busy) j →
    (∀ z ∈ Z, z.2.2.1.1.1 = h.topID J → z.2.2.2.1 ≠ (h.CutId j,f)) →
    h.Factor j B.proposal f none

structure Delivery (B : h.Bag) (c : Stamp h) (Z : List Entry) : Prop where
  fresh : (Z.map Prod.fst).Nodup
  legal : ∀ v ∈ Z, proper B v ∧ ∃ x ∈ share B c, v.1 = num x
  cover : ∀ x ∈ share B c, ∃ v ∈ Z, v.1 = num x
  full : ∀ J busy, c = latest B J → ∀ v ∈ Z, reports B J busy v
  missing : ∀ J busy, c = latest B J → Missing B J busy Z

theorem id_eq (J : h.Peak) : h.CutId J.val = h.topID J := by
  rw [CutId,GMP.Search.Cuts.Family.cid,ite_eq_left (h.peak J).2];rfl

theorem reports.label (t : reports B J busy v) : v.2.2.1.1.1 = h.topID J := by
  obtain ⟨y,_,eq⟩ := t.detail
  rw [eq]; exact id_eq _

theorem latest_share (B : h.Bag) (J : h.Peak) :
    share B (latest B J) = h.cluster J.val B.proposal := by
  rw [latest,share,ite_eq_left rfl,h.peak_part]; rfl

theorem from_shell (t : Forecast h J.val B.proposal (B.anchor J busy)
    (B.count (.inl J)) Z₁) : Delivery B (latest B J) Z₁ := by
  refine ⟨t.fresh,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨x,m,eq,_⟩ := (t.tells v hv).point
    exact ⟨.inr ⟨J,busy,t.tells _ hv⟩,x,(latest_share _ _).symm ▸ m,eq⟩
  · rw [latest_share]; exact t.inside
  · intro K pos eq
    obtain rfl : J = K := Sum.inl.inj (congrArg Prod.fst (Sum.inr.inj eq))
    exact t.tells
  intro K pos eq
  obtain rfl : J = K := Sum.inl.inj (congrArg Prod.fst (Sum.inr.inj eq))
  intro j f site absent
  exact t.absent site fun z hz => absent z hz (reports.label (busy := busy) (t.tells _ hz))

theorem skipped (gap : i ≠ B.count g) : Delivery B (.inr (g,i)) [] := by
  refine ⟨by simp,by simp,?_,?_,?_⟩
  · rw [share,ite_eq_right gap];simp
  · intro J pos eq; simp
  intro J pos eq
  have e := Sum.inr.inj eq
  exact (gap ((congrArg Prod.snd e).trans
    (congrArg B.count (congrArg Prod.fst e).symm))).elim

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}


def root (i : ℕ) : Offering.Roll := #[Offering.blank i]
def loose (i : ℕ) : Offering.Roll := #[Offering.blank i,Offering.blank (i+1)]

theorem from_root (B : h.Bag) (z : Fin n) :
    Delivery B (.inl z) (root (num (unitRow m (2*m+n) z))).toList := by
  have eq : (root (num (unitRow m (2*m+n) z))).toList =
      [Offering.blank (num (unitRow m (2*m+n) z))] := rfl
  rw [eq]
  refine ⟨by simp,?_,?_,?_,?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨.inl rfl,_,mem_singleton.mpr rfl,rfl⟩
  · intro x mx; obtain rfl := mem_singleton.mp mx
    exact ⟨_,List.mem_singleton.mpr rfl,rfl⟩
  · intro J _ e; cases e
  intro J _ e; cases e

theorem direct_count (B : h.Bag) (p : h.Loose) :
    B.count (.inr p) = if p.val ∈ B.proposal then 1 else 0 := by
  rw [B.count_at,h.loose_part]
  split
  · rename_i mp
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr mp),card_singleton]
  rename_i off
  rw [show B.proposal ∩ {p.val} = ∅ by ext x; simp; aesop,card_empty]

theorem from_loose (ok : valid B (.inr (.inr p,i))) :
    Delivery B (.inr (.inr p,i)) (loose (2*p.val.val+1)).toList := by
  have rr := ok
  rw [valid,direct_count] at rr
  split at rr
  · rename_i chosen
    have eq : i = B.count (.inr p) := by rw [direct_count,ite_eq_left chosen];omega
    have both (b : Bool) : Sum.inl (p.val,b) ∈ share B (.inr (.inr p,i)) :=
      together.mpr ⟨eq,chosen,(h.group_loose p).mpr rfl⟩
    let f := fun b : Bool => num (n := n) (Sum.inl (p.val,b))
    change Delivery B _ [Offering.blank (f false),Offering.blank (f true)]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [f,Offering.blank,num,Tree.inputId]
    · intro v hv
      simp at hv
      rcases hv with rfl|rfl
      · exact ⟨.inl rfl,_,both false,rfl⟩
      exact ⟨.inl rfl,_,both true,rfl⟩
    · intro x mx
      obtain ⟨q,_,e,_,b,rfl⟩ := (share_parts _ _ _ _).mp mx
      obtain rfl : q = p.val := (h.group_loose p).mp e
      cases b
      · exact ⟨_,List.mem_cons_self,rfl⟩
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl),rfl⟩
    · intro J _ e; cases e
    intro J _ e; cases e
  omega

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}


variable {c : Stamp h} {F : ℕ → Offering.Roll} {Z₁ : List Entry}

structure Printed (B : h.Bag) (Z : List Entry) : Prop where
  fresh : (Z.map Prod.fst).Nodup
  legal : ∀ v ∈ Z, proper B v ∧ ∃ x ∈ B.U, v.1 = num x
  cover : ∀ x ∈ B.U, ∃ v ∈ Z, v.1 = num x
  issued : ∀ J busy, ∀ x ∈ h.cluster J.val B.proposal,
    ∃ v ∈ Z, v.1 = num x ∧ reports B J busy v
  missing : ∀ J busy, Missing B J busy Z

theorem Printed.length (ready : Printed B Z₁) : Z₁.length ≤ 4*(B.days*(k+1)) := by
  have sub : (Z₁.map Prod.fst).toFinset ⊆ B.U.image num := by
    intro i mi
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mi)
    obtain ⟨x,m,e⟩ := (ready.legal v mv).2
    exact mem_image.mpr ⟨_,m,e.symm⟩
  have h := ((card_le_card sub).trans card_image_le).trans (amount B)
  rwa [List.toFinset_card_of_nodup ready.fresh,List.length_map] at h

def Publishes (B : h.Bag) (A : Axis.Tape) (F : ℕ → Offering.Roll) :=
  ∀ i < B.days * stride k, ∀ z, valid B z → Marked h (read k A i) z → Delivery B z (F i).toList

theorem separate (g : Grid B B.days A) (pr : Publishes B A F)
    (a : i < B.days * stride k) (b : j < B.days * stride k)
    (ne : i ≠ j) : List.Disjoint ((F i).toList.map Prod.fst) ((F j).toList.map Prod.fst) := by
  intro n left right
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp left
  obtain ⟨v,mv,e⟩ := List.mem_map.mp right
  obtain ⟨c,mc,ic⟩ := g.covers _ a
  obtain ⟨d,md,jd⟩ := g.covers _ b
  obtain ⟨x,mx,ex⟩ := ((pr _ a c mc ic).legal _ mu).2
  obtain ⟨y,my,ey⟩ := ((pr _ b d md jd).legal _ mv).2
  obtain rfl := Names.injective (ey.symm.trans (e.trans ex))
  obtain rfl := sole mx my
  exact ne ((g.exact _ mc).unique ⟨a,ic⟩ ⟨b,jd⟩)

theorem print (g : Grid B B.days A) (pr : Publishes B A F) :
    Printed B (Stream.joined F (B.days*stride k)) := by
  constructor
  · rw [Stream.joined,List.map_flatMap,List.nodup_flatMap]
    refine ⟨?_,List.nodup_range.pairwise_of_forall_ne ?_⟩
    · intro i hi
      obtain ⟨u,m,t⟩ := g.covers i (List.mem_range.mp hi)
      exact (pr _ (List.mem_range.mp hi) u m t).fresh
    intro i hi j hj ne
    exact separate g pr (List.mem_range.mp hi) (List.mem_range.mp hj) ne
  · intro v hv
    obtain ⟨i,hi,mv⟩ := Stream.joined_members.mp hv
    obtain ⟨u,m,t⟩ := g.covers i hi
    obtain ⟨z,x,mx,e⟩ := (pr i hi u m t).legal _ mv
    exact ⟨z,x,share_subset m mx,e⟩
  · intro x mx
    obtain ⟨u,m,t⟩ := assigned mx
    obtain ⟨i,⟨hi,hit⟩,_⟩ := g.exact _ m
    obtain ⟨v,hv,eq⟩ := (pr i hi u m hit).cover _ t
    exact ⟨v,Stream.joined_members.mpr ⟨i,hi,hv⟩,eq⟩
  · intro J busy x mx
    have on : valid B (latest B J) := ⟨busy,le_rfl⟩
    obtain ⟨i,⟨hi,hit⟩,_⟩ := g.exact _ on
    have t := pr i hi _ on hit
    obtain ⟨v,hv,eq⟩ := t.cover x (by rw [latest_share];exact mx)
    exact ⟨v,Stream.joined_members.mpr ⟨i,hi,hv⟩,eq,t.full _ busy rfl v hv⟩
  intro J busy j f site absent
  have on : valid B (latest B J) := ⟨busy,le_rfl⟩
  obtain ⟨i,⟨hi,hit⟩,_⟩ := g.exact _ on
  exact (pr i hi _ on hit).missing J busy rfl site
    fun z mz => absent z (Stream.joined_members.mpr ⟨i,hi,mz⟩)

end GMP.Panels.Thick.Census
