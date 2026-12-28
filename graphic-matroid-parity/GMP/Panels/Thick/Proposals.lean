import GMP.Panels.Thick.Readout
import GMP.Panels.Thick.Buckets
import GMP.Local.Focus

/-!
# Witnesses on branches off the anchor path

Assign each pair to its meeting point with the occupied terminal.
Pairs descending through a side branch are grouped by its first cut.
Only the first member of such a group can initiate a child computation.
The resulting two slots per pair suffice for every required factor.
-/

namespace GMP.Panels.Thick.Offering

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
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Navigation
variable {X : Array ℕ} {Y : Array Bit} {Z₀ : ℕ} {idx : ℕ} {p₁ : Fin m}
  {E₁ : Decoder.Schedule X.size (Q ∩ h.pairs i)}



structure Site (h : FrozenChart G s t k a) (i : ℕ) (x : Node n m) (j : ℕ) : Prop where
  valid : h.family.keep k j
  sub : h.members j ⊆ h.members i
  point : x ∈ h.members j

structure Limb (h : FrozenChart G s t k a) (i : ℕ) (x : Node n m) (j d : ℕ) : Prop
    extends Site h i x j where
  child : d ∈ h.children j
  side : x ∉ h.members d

theorem Site.direct (s : Site h i x j) (v : h.exposedHere j y) :
    h.Junction i x y j :=
  ⟨s.valid,s.sub,s.point,v.1,fun z mz _ => v.2 z mz⟩

theorem Site.limb (site : Site h i x j) (hi : h.family.keep k i)
    (vis : (h.visible i Q).coeff x ≠ 0)
    (child : d ∈ h.children j) (le : h.target d Q < h.target j Q) :
    Limb h i x j d := by
  obtain ⟨onX,nt⟩ := h.visible_iff.mp vis
  have live := h.visible_iff.mpr ⟨h.propagate hi site.valid site.sub onX site.point,nt⟩
  exact ⟨site,child,fun mx => le.ne ((h.enter_equal site.valid child live).mp mx).2⟩

theorem Limb.keep (l : Limb h i x j d) : h.family.keep k d := (h.mem_children.mp l.child).1

theorem Limb.inside (l : Limb h i x j d) : h.members d ⊆ h.members i :=
  (h.mem_children.mp l.child).2.1.1.trans l.sub

theorem Limb.join (l : Limb h i x j d) (my : y ∈ h.members d) :
    h.Junction i x y j := by
  refine ⟨l.valid,l.sub,l.point,(h.mem_children.mp l.child).2.1.1 my,?_⟩
  intro u mu a b
  by_cases eq : u = d
  · exact l.side (eq ▸ a)
  exact disjoint_left.mp (h.child_disjoint mu l.child eq) b my

theorem Limb.present (l : Limb h i x j d) (inSide : y ∈ h.members d)
    (jump : Jumps h H table) :
    junction h.charts H table (num x) (num y) = (h.CutId j,h.CutId d) :=
  Prod.ext (jump.meet (l.join inSide)).1 ((jump.meet (l.join inSide)).2.child l.child inSide)

theorem move_side {c : Bool} (hj : h.family.keep k j)
    (raw : h.exposedHere j (.inl (p₁,b))) : h.exposedHere j (.inl (p₁,c)) := by
  refine ⟨(h.endpoint hj.1 p₁ c).mp ((h.endpoint hj.1 p₁ b).mpr raw.1),?_⟩
  intro d md mx
  have hd := (h.mem_children.mp md).1
  exact raw.2 d md ((h.endpoint hd.1 p₁ b).mp ((h.endpoint hd.1 p₁ c).mpr mx))

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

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
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Navigation
variable {X : Array ℕ} {Y : Array Bit} {Z₀ : ℕ} {idx : ℕ} {p₁ : Fin m}
  {E₁ : Decoder.Schedule X.size (Q ∩ h.pairs i)}



def location (c : Ancestry.Charts) (H : ℕ) (a : Sparse) (x : ℕ) (X : Array ℕ) (p : ℕ) :=
  junction c H a x (2 * Buckets.idAt X p + 1)

def route (c : Ancestry.Charts) (H : ℕ) (a : Sparse) (x : ℕ) (X : Array ℕ) (p : ℕ) :=
  (location c H a x X p).2

structure Trace (h : FrozenChart G s t k a) (i : ℕ) (Q : UMP.Selection m) (x : Node n m)
    (H : ℕ) (a : Sparse) (X : Array ℕ)
    (E : Decoder.Schedule X.size (Q ∩ h.pairs i)) : Prop where
  valid : h.family.keep k i
  member : x ∈ h.members i
  jumps : Jumps h H a
  ids : Decoder.Encodes X (Fin.val ∘ E.id)

theorem Trace.chosen (_ : Trace h i Q x H table X E₁) (p : Fin X.size) :
    E₁.id p ∈ Q ∩ h.pairs i := (E₁.all _).mpr ⟨p,rfl⟩

theorem Trace.loc (t : Trace h i Q x H table X E₁) (p : Fin X.size) :
    location h.charts H table (num x) X p.val =
      junction h.charts H table (num x) (num (n := n) (.inl (E₁.id p,false))) := by
  rw [location,Buckets.id_eq t.ids p]; rfl

theorem Trace.classify (tr : Trace h i Q x H table X E₁) (p : Fin X.size) :
    ∃ j, Site h i x j ∧ (location h.charts H table (num x) X p.val).1 = h.CutId j ∧
      ((h.exposedHere j (.inl (E₁.id p,false)) ∧ route h.charts H table (num x) X p.val = 0) ∨
       ∃ d, Limb h i x j d ∧ E₁.id p ∈ h.pairs d ∧
         route h.charts H table (num x) X p.val = h.CutId d) := by
  rw [route,tr.loc]
  obtain ⟨j,p₀,site,dir⟩ := tr.jumps.junction_exists tr.valid tr.member
    ((h.endpoint tr.valid.1 _ false).mp (mem_inter.mp (tr.chosen p)).2)
  have a : Site h i x j := ⟨p₀.keep,p₀.sub,p₀.meet.1⟩
  refine ⟨j,a,site,?_⟩
  rcases dir with ⟨eq,hx⟩ | ⟨d,c,my,eq⟩
  · exact .inl ⟨hx,eq⟩
  exact .inr ⟨d,⟨a,c,fun mx => p₀.meet.2.2 d c mx my⟩,
    (h.endpoint (h.mem_children.mp c).1.1 _ _).mpr my,eq⟩

theorem Trace.bounded (tr : Trace h i Q x H table X E₁) (p : ℕ) (hp : p < X.size) :
    route h.charts H table (num x) X p < Navigation.span n m := by
  obtain ⟨_,_,_,⟨_,eq⟩|⟨d,l,_,eq⟩⟩ := tr.classify ⟨p,hp⟩
  · rw [eq]; have := span_chart n m; omega
  rw [eq]; have := span_chart n m; have := h.cut_lt l.keep; omega

theorem Trace.hit (tr : Trace h i Q x H table X E₁) (l : Limb h i x j d)
    (p : Fin X.size) (u : E₁.id p ∈ h.pairs d) :
    location h.charts H table (num x) X p.val = (h.CutId j,h.CutId d) := by
  rw [tr.loc]; exact l.present ((h.endpoint l.keep.1 _ false).mp u) tr.jumps

theorem Trace.iff (tr : Trace h i Q x H table X E₁) (l : Limb h i x j d)
    (p : Fin X.size) : route h.charts H table (num x) X p.val = h.CutId d ↔
      E₁.id p ∈ Q ∩ h.pairs d := by
  constructor
  · intro hp
    obtain ⟨_,_,_,⟨_,eq⟩|⟨u,leaf,mem,eq⟩⟩ := tr.classify p
    · exact ((cid_pos h.family k d).ne (eq.symm.trans hp)).elim
    obtain rfl := h.frame.date.cid_inj leaf.keep l.keep (eq.symm.trans hp)
    exact mem_inter.mpr ⟨(mem_inter.mp (tr.chosen p)).1,mem⟩
  · intro e; exact congrArg Prod.snd (tr.hit l p (mem_inter.mp e).2)

theorem Trace.recorded (tr : Trace h i Q x H table X E₁) (l : Limb h i x j d) :
    Decoder.Recorded (Q ∩ h.pairs d) (Buckets.select X
      (Buckets.make (Navigation.span n m) X.size (route h.charts H table (num x) X)) (h.CutId d)) := by
  apply Buckets.recorded tr.ids (Buckets.complete tr.bounded) _ _ (tr.iff l)
  · have := h.cut_lt l.keep; have := span_chart n m; omega
  intro p hp
  obtain ⟨a,b⟩ := mem_inter.mp hp
  exact mem_inter.mpr ⟨a,h.pair_subset l.inside b⟩

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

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
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Navigation
variable {X : Array ℕ} {Y : Array Bit} {Z₀ : ℕ} {idx : ℕ} {p₁ : Fin m}
  {E₁ : Decoder.Schedule X.size (Q ∩ h.pairs i)}



abbrev Paper := (ℕ × ℕ) × ℕ × Plugs.Units
abbrev Pair := Paper × Paper

def noneHere : Paper := ((0,0),0,0,0)

def issue (day j t a : ℕ) : Paper :=
  if t ≤ day then ((j,day-t),a,a,0) else noneHere

def square (a : Trail.Source) (day j v : ℕ) : Pair :=
  (issue day j (age a v) v,issue day j (age a (v+1)) (v+1))

def single (a : Pair) (b : Bool) : Paper := if b then a.2 else a.1

def singleAt (h : FrozenChart G s t k a) (j : ℕ) (p : Fin m) (b : Bool) : Paper :=
  issue (h.day j) (h.CutId j) (h.level (.inl (p,b))) (num (n := n) (.inl (p,b)))

theorem take_square (h : FrozenChart G s t k a) (j : ℕ) (p : Fin m) (b : Bool) :
    single (square (Trail.source h) (h.day j) (h.CutId j) (2*p.val+1)) b =
      singleAt h j p b := by
  unfold singleAt
  rw [← age_at]
  cases b <;> rfl

def Held (h : FrozenChart G s t k a) (j : ℕ) (Q : UMP.Selection m) (v : Paper) :=
  ∃ x E, h.Factor j Q v.1.2 (some (x,E)) ∧ v.2.1 = num x ∧ h.Shows v.2.2 E

def Safe (h : FrozenChart G s t k a) (j : ℕ) (Q : UMP.Selection m) (v : Paper) :=
  v.1.1 ≠ 0 → v.1.1 = h.CutId j ∧ Held h j Q v

def claims (v : Pair) (j u : ℕ) := ∃ b, (single v b).1 = (j,u)

theorem direct_safe (mem : p₁ ∈ Q) (direct : h.exposedHere j (.inl (p₁,b))) :
    Safe h j Q (singleAt h j p₁ b) := by
  unfold Safe singleAt issue
  split
  · rename_i e
    refine fun _ => ⟨rfl,.inl (p₁,b),_,.single ?_,rfl,?_⟩
    · exact mem_filter.mpr ⟨h.original_iff.mpr ⟨p₁,mem,b,rfl⟩,direct,Nat.add_sub_of_le e⟩
    · refine ⟨.inr ⟨.inl (p₁,b),rfl,trivial⟩,.inl rfl,?_⟩
      ext v
      simp only [readUnits,Pi.add_apply,unitOf_name,unitOf_zero,add_zero]
  exact fun ne => (ne rfl).elim

theorem direct_claim {u : ℕ} (slot : Sum.inl (p₁,b) ∈ h.directSlots j Q u) :
    (singleAt h j p₁ b).1 = (h.CutId j,u) := by
  have eq := (mem_filter.mp slot).2.2
  unfold singleAt issue
  rw [← eq,ite_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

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
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Navigation
variable {X : Array ℕ} {Y : Array Bit} {Z₀ : ℕ} {idx : ℕ} {p₁ : Fin m}
  {E₁ : Decoder.Schedule X.size (Q ∩ h.pairs i)}



abbrev Advice := (ℕ × ℕ) × (ℕ × ℕ) × Pair
abbrev Input := Call × Sparse × ℕ × Report
abbrev Table := Input × Sparse

def listing (q : Input) := q.1.2.2.2.2
def chart (q : Input) := q.1.2.2.2.1.1.2.2
def steps (q : Input) := q.1.1.1.1
def cap (q : Input) := q.1.1.1.2
def label (q : Input) (p : ℕ) := location (chart q) (steps q) q.1.1.2 q.2.2.1 (listing q) p
def tag (q : Input) (p : ℕ) := (label q p).2
def groups (q : Input) := Buckets.make (cap q) (listing q).size (tag q)
def score (q : Input) (j : ℕ) :=
  loadOf (chart q) (steps q) (cap q) q.2.2.2.2.2.1 j

def drop : Advice := ((0,0),(0,0),noneHere,noneHere)
def split (j d day ht : ℕ) : Advice := ((j,day-ht),(d,ht),noneHere,noneHere)
def line (v : Pair) : Advice := ((0,0),(0,0),v)

def decideAt (A : Pair) (j d y hp hd lead p : ℕ) :=
  if d = 0 then line A
  else if lead = p ∧ hd < hp ∧ hd ≤ y then split j d y hd
  else drop

def advise (z : Table × ℕ) :=
  let r := z.1.1
  let k := label r z.2
  let d := r.2.1.value k.1
  let y := 2*Buckets.idAt (listing r) z.2+1
  decideAt (square r.1.2.2.2.1.1 d k.1 y) k.1 k.2 d (score r k.1) (score r k.2)
    (Buckets.entry z.1.2 (listing r).size k.2 0) z.2

def ready (v : Advice) := v.2.1.1 ≠ 0
def send (v : Advice) (p : ℕ × ℕ) (r : Report) : Pair :=
  ((v.1,r.2.2.2,Plugs.restrict (p,r.2.1)),noneHere)

def exampleAt (h : FrozenChart G s t k a) (L : Library) (P : Tour.Points) (i : ℕ)
    (Q : UMP.Selection m) (x : Node n m) (T U : Sparse) (X : Array ℕ) (r : Report) : Input :=
  (submit (header n m,T) h L P i Q X,U,num x,r)

variable {U : Sparse} {V : Report} {r₀ : Input}
structure Correct (h : FrozenChart G s t k a) (L : Library) (P : Tour.Points) (i : ℕ)
    (Q : UMP.Selection m) (x : Node n m) (T U : Sparse) (X : Array ℕ) (V : Report)
    (E : Decoder.Schedule X.size (Q ∩ h.pairs i)) : Prop
    extends Trace h i Q x (depth n) T X E where
  base : Base h L P
  dates : Dated h U
  record : Decoder.Recorded (Q ∩ h.pairs i) X
  full : Complete h i Q X V
  lit : h.Illuminated Q
  vis : (h.visible i Q).coeff x ≠ 0

def plan (r : Input) (p : ℕ) := advise ((r,groups r),p)
def branch (r : Input) (d : ℕ) := Buckets.select (listing r) (groups r) d
def sizeAt (r : Input) (p : ℕ) := Buckets.count (tag r) (listing r).size p

theorem Correct.routed (ok : Correct h L P i Q x table U X V E₁) :
    tag (exampleAt h L P i Q x table U X V) =
    route h.charts (depth n) table (num x) X := by
  unfold tag label chart
  change (fun p => route L.1.2.2 (depth n) table (num x) X p) = _
  rw [ok.base.lib.source]; rfl

theorem Correct.grade (ok : Correct h L P i Q x table U X V E₁)
    (hj : h.family.keep k j) (s : h.members j ⊆ h.members i) :
    score (exampleAt h L P i Q x table U X V) (h.CutId j) = h.target j Q := by
  change loadOf L.1.2.2 (depth n) (Navigation.span n m) V.2.2.1 _ = _
  rw [ok.base.lib.source]; exact ok.full.height ok.base.size hj s ok.record

theorem Correct.bound (ok : Correct h L P i Q x table U X V E₁)
    (p : ℕ) (hp : p < X.size) :
    tag (exampleAt h L P i Q x table U X V) p < Navigation.span n m := by
  rw [ok.routed]; exact ok.bounded p hp

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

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
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Navigation
variable {X : Array ℕ} {Y : Array Bit} {Z₀ : ℕ} {idx : ℕ} {p₁ : Fin m}
  {E₁ : Decoder.Schedule X.size (Q ∩ h.pairs i)}

variable {U : Sparse} {V : Report} {p : Fin X.size} {e₁ : ℕ}
local notation "env" => exampleAt h L P i Q x table U X V
local notation "lanes" => tag env
local notation "Cert" => Correct h L P i Q x table U X V E₁



theorem Correct.place (ok : Cert) (p : Fin X.size) :
    label env p.val =
      junction h.charts (depth n) table (num x) (num (n := n) (.inl (E₁.id p,false))) := by
  change location L.1.2.2 (depth n) table (num x) X p.val = _
  rw [ok.base.lib.source]; exact ok.loc p

theorem Correct.command (ok : Cert) {j d : ℕ} (p : Fin X.size)
    (step : label env p.val = (j,d)) :
    plan env p.val =
      decideAt (square (Trail.source h) (U.value j) j (2*(E₁.id p).val+1)) j d
        (U.value j) (score env j) (score env d)
        (Buckets.first lanes X.size d) p.val := by
  have lead := (Buckets.complete ok.bound).first_eq p.isLt (ok.bound _ p.isLt)
  have eq : lanes p.val = d := congrArg Prod.snd step
  rw [eq] at lead
  change Buckets.entry (groups env) X.size d 0 = _ at lead
  unfold plan advise
  dsimp only
  rw [step]
  change decideAt (square L.1 (U.value j) j (2*Buckets.idAt X p.val+1)) j d
      (U.value j) (score env j) (score env d) (Buckets.entry _ X.size d 0) _ = _
  rw [ok.base.lib.source,Buckets.id_eq ok.ids,lead]

theorem Correct.direct (ok : Cert) (site : Site h i x j)
    (raw : h.exposedHere j (.inl (E₁.id p,b))) :
    plan env p.val =
      line (square (Trail.source h) (h.day j) (h.CutId j) (2*(E₁.id p).val+1)) := by
  have d := move_side (c := false) site.valid raw
  have atP := ok.jumps.meet (site.direct d)
  have atL : label env p.val = (h.CutId j,0) := (ok.place p).trans (Prod.ext atP.1 (atP.2.zero d))
  rw [ok.command p atL,ok.dates site.valid (from_direct site.valid raw)]; rfl

theorem Correct.side (ok : Cert) (l : Limb h i x j d)
    (hit : E₁.id p ∈ h.pairs d) :
    plan env p.val =
      if Buckets.first lanes X.size (h.CutId d) = p.val ∧
        h.target d Q < h.target j Q ∧ h.target d Q ≤ h.day j then
          split (h.CutId j) (h.CutId d) (h.day j) (h.target d Q)
      else drop := by
  have showAt := (ok.place p).trans (l.present ((h.endpoint l.keep.1 _ false).mp hit) ok.jumps)
  rw [ok.command p showAt,ok.grade l.valid l.sub,ok.grade l.keep l.inside,decideAt,
    ite_eq_right (cid_pos h.family k d).ne']
  by_cases low : h.target d Q < h.target j Q
  · rw [ok.dates l.valid (day_required l.valid l.child low)]
  simp only [low,false_and,and_false,ite_false]

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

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
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Navigation
variable {X : Array ℕ} {Y : Array Bit} {Z₀ : ℕ} {idx : ℕ} {p₁ : Fin m}
  {E₁ : Decoder.Schedule X.size (Q ∩ h.pairs i)}

variable {U : Sparse} {V : Report} {p : Fin X.size} {e₁ : ℕ}
local notation "env" => exampleAt h L P i Q x table U X V
local notation "lanes" => tag env
local notation "Cert" => Correct h L P i Q x table U X V E₁



structure Turn (h : FrozenChart G s t k a) (Q : UMP.Selection m) (r : Input) (p d : ℕ) : Prop where
  valid : h.family.keep k d
  used : h.used Q d
  code : (plan r p).2.1 = (h.CutId d,h.target d Q)
  count : Buckets.size (groups r) (listing r).size (h.CutId d) = sizeAt r p
  read : Decoder.Recorded (Q ∩ h.pairs d) (branch r (h.CutId d))

theorem Correct.turn (ok : Cert) (l : Limb h i x j d) (hit : E₁.id p ∈ h.pairs d)
    (lead : Buckets.first lanes X.size (h.CutId d) = p.val)
    (res : (plan env p.val).2.1 = (h.CutId d,h.target d Q)) :
    Turn h Q env p.val d := by
  have a := h.used_iff.mpr ⟨_,mem_inter.mpr ⟨(mem_inter.mp (ok.chosen p)).1,hit⟩⟩
  refine ⟨l.keep,a,res,?_,?_⟩
  · have eq : lanes p.val = h.CutId d := by
      rw [ok.routed]
      exact congrArg Prod.snd (ok.hit l p hit)
    have fit := (Buckets.complete ok.bound).lengths _ (ok.bound _ p.isLt)
    rw [eq] at fit
    change Buckets.size (groups env) X.size (h.CutId d) = Buckets.count lanes X.size p.val
    rw [Buckets.count,eq,ite_eq_left lead]; exact fit
  change Decoder.Recorded _ (Buckets.select X
    (Buckets.make (Navigation.span n m) X.size lanes) (h.CutId d))
  rw [ok.routed]; exact ok.recorded l

theorem Correct.prepared (ok : Cert) {p : Fin X.size} (go : ready (plan env p.val)) :
    ∃ d, Turn h Q env p.val d := by
  obtain ⟨j,site,_,⟨raw,_⟩|⟨d,l,hit,_⟩⟩ := ok.classify p
  · rw [ok.direct site raw] at go
    exact (go rfl).elim
  have side := ok.side l hit
  split at side
  · rename_i branch
    exact ⟨d,ok.turn l hit branch.1 (by rw [side]; rfl)⟩
  rw [side] at go
  exact (go rfl).elim

structure Proved (h : FrozenChart G s t k a) (Q : UMP.Selection m)
    (r : Input) (p : ℕ) (pair : Pair) : Prop where
  idle : ¬ ready (plan r p) → pair = (plan r p).2.2
  ran : ∀ {d}, Turn h Q r p d → ∃ w, Complete h d Q (branch r (h.CutId d)) w ∧
    pair = send (plan r p) (n,m) w

variable {pair : Pair}

theorem Proved.direct (pr : Proved h Q env p.val pair) (ok : Cert) (site : Site h i x j)
    (raw : h.exposedHere j (.inl (E₁.id p,b))) (c : Bool) :
    single pair c = singleAt h j (E₁.id p) c := by
  rw [pr.idle (by rw [ok.direct site raw]; exact fun ne => ne rfl),ok.direct site raw]
  exact take_square _ _ _ _

theorem Proved.side (pr : Proved h Q env p.val pair) (ok : Cert)
    (l : Limb h i x j d) (hit : E₁.id p ∈ h.pairs d)
    (lead : Buckets.first lanes X.size (h.CutId d) = p.val)
    (low : h.target d Q < h.target j Q) (bound : h.target d Q ≤ h.day j) :
    ∃ w, Complete h d Q (branch env (h.CutId d)) w ∧
      pair = send (split (h.CutId j) (h.CutId d) (h.day j) (h.target d Q)) (n,m) w := by
  have side := (ok.side l hit).trans (ite_eq_left ⟨lead,low,bound⟩)
  obtain ⟨w,r,eq⟩ := pr.ran (ok.turn l hit lead (by rw [side]; rfl))
  exact ⟨w,r,eq.trans (by rw [side])⟩

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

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
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Navigation
variable {X : Array ℕ} {Y : Array Bit} {Z₀ : ℕ} {idx : ℕ} {p₁ : Fin m}
  {E₁ : Decoder.Schedule X.size (Q ∩ h.pairs i)}

variable {U : Sparse} {V : Report} {p : Fin X.size} {e₁ : ℕ}
local notation "env" => exampleAt h L P i Q x table U X V
local notation "lanes" => tag env
local notation "Cert" => Correct h L P i Q x table U X V E₁



variable {pair : Pair} {offers : ℕ → Pair}

theorem Proved.sound (pr : Proved h Q env p.val pair) (ok : Cert) (b : Bool) :
    ∃ j, Site h i x j ∧ Safe h j Q (single pair b) := by
  obtain ⟨j,site,_,⟨raw,_⟩|⟨d,l,hit,_⟩⟩ := ok.classify p
  · exact ⟨j,site,by
      rw [pr.direct ok site raw]
      exact direct_safe (mem_inter.mp (ok.chosen p)).1 (move_side site.valid raw)⟩
  refine ⟨j,site,?_⟩
  by_cases run : Buckets.first lanes X.size (h.CutId d) = p.val ∧
      h.target d Q < h.target j Q ∧ h.target d Q ≤ h.day j
  · obtain ⟨w,r,eq⟩ := pr.side ok l hit run.1 run.2.1 run.2.2
    rw [eq]
    cases b
    · obtain ⟨y,read,addr⟩ := r.reads
      have a := h.used_iff.mpr ⟨_,mem_inter.mpr ⟨(mem_inter.mp (ok.chosen p)).1,hit⟩⟩
      exact fun _ => ⟨rfl,y,h.lifted d Q,.branch
        ⟨l.child,a,Nat.add_sub_of_le run.2.2,run.2.1⟩ read,addr,r.lift⟩
    exact fun ne => (ne rfl).elim
  have eq := (ok.side l hit).trans (ite_eq_right run)
  rw [pr.idle (by rw [eq]; exact fun ne => ne rfl),eq]
  cases b <;> exact fun ne => (ne rfl).elim

def Booked (h : FrozenChart G s t k a) (i : ℕ) (Q : UMP.Selection m) (x : Node n m)
    (v : Paper) :=
  v.1.1 ≠ 0 → ∃ j, Site h i x j ∧ v.1.1 = h.CutId j ∧ Held h j Q v

theorem Proved.booked (pr : Proved h Q env p.val pair) (ok : Cert) (b : Bool) :
    Booked h i Q x (single pair b) := by
  obtain ⟨j,s,f⟩ := pr.sound ok b
  exact fun ne => ⟨j,s,f ne⟩

theorem Correct.raw (ok : Cert) (done : ∀ p : Fin X.size, Proved h Q env p.val (offers p.val))
    (site : Site h i x j) (slot : y ∈ h.directSlots j Q e₁) :
    ∃ p : Fin X.size, claims (offers p.val) (h.CutId j) e₁ := by
  obtain ⟨p,mem,b,rfl⟩ := h.original_iff.mp (mem_filter.mp slot).1
  have raw := (mem_filter.mp slot).2.1
  have loc := (h.endpoint ok.valid.1 p b).mpr (site.sub raw.1)
  obtain ⟨z,rfl⟩ := (E₁.all p).mp (mem_inter.mpr ⟨mem,loc⟩)
  exact ⟨z,b,by rw [(done z).direct ok site raw,direct_claim slot]⟩

theorem Correct.edge (ok : Cert) (l : Limb h i x j d) (used : h.used Q d) :
    ∃ p : Fin X.size, E₁.id p ∈ h.pairs d ∧ Buckets.first lanes X.size (h.CutId d) = p.val := by
  obtain ⟨u,w⟩ := h.used_iff.mp used
  obtain ⟨a,b⟩ := mem_inter.mp w
  obtain ⟨p,rfl⟩ := (E₁.all u).mp (mem_inter.mpr ⟨a,h.pair_subset l.inside b⟩)
  have eq : lanes p.val = h.CutId d := by rw [ok.routed]; exact (ok.iff l p).mpr w
  obtain ⟨lt,lead⟩ := Buckets.leader p.isLt eq
  refine ⟨⟨_,lt⟩,(mem_inter.mp ((ok.iff l _).mp ?_)).2,rfl⟩
  rw [← ok.routed]; exact lead

theorem Correct.child (ok : Cert) (done : ∀ p : Fin X.size, Proved h Q env p.val (offers p.val))
    (site : Site h i x j) (low : h.turning j Q e₁ d) :
    ∃ p : Fin X.size, claims (offers p.val) (h.CutId j) e₁ := by
  obtain ⟨child,used,sum,lt⟩ := low
  have l := site.limb ok.valid ok.vis child lt
  obtain ⟨p,hit,lead⟩ := ok.edge l used
  obtain ⟨r,_,eq⟩ := (done p).side ok l hit lead lt (by omega)
  refine ⟨p,false,?_⟩
  rw [eq]
  change (h.CutId j,h.day j - h.target d Q) = _
  rw [← sum,Nat.add_sub_cancel_left]

theorem Correct.no_offer (ok : Cert) (done : ∀ p : Fin X.size, Proved h Q env p.val (offers p.val))
    (site : Site h i x j) (absent : ∀ p : Fin X.size, ¬ claims (offers p.val) (h.CutId j) e₁) :
    h.Factor j Q e₁ none := by
  exact .skip (fun _ slot => (ok.raw done site slot).elim absent)
    (fun _ low => (ok.child done site low).elim absent)

end GMP.Panels.Thick.Offering
