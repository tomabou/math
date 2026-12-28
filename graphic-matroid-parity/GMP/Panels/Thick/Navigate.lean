import GMP.Panels.Thick.Ascent
import GMP.Panels.Thick.Interface
import GMP.Local.Junction

/-!
# Locating a branch from two physical names
-/

namespace GMP.Panels.Thick.Navigation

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

def start (c : Ancestry.Charts) (x : ℕ) := (Ancestry.raw c x).smallest

theorem start_raw (h : FrozenChart G s t k a) (x : Node n m) :
    start h.charts (num x) = (h.family.cursor k (.raw x)).1 := by
  have eq := (h.charts_ready.raw_info (GMP.Search.Names.bound x)).1
  exact eq.trans (h.recorded.raw x)

theorem start_inner (hi : h.family.keep k i) (mx : x ∈ h.members i) :
    ∃ j, h.family.keep k j ∧ h.exposedHere j x ∧ h.members j ⊆ h.members i ∧
      start h.charts (num x) = h.CutId j := by
  have mem : i ∈ h.family.chain k (.raw x) := mem_chain.mpr ⟨hi,
    singleton_subset_iff.mpr mx,by simp⟩
  have non : (h.family.chain k (.raw x)).Nonempty := ⟨i,mem⟩
  let j := (h.family.chain k (.raw x)).min' non
  have a : j ∈ h.family.chain k (.raw x) := min'_mem _ _
  obtain ⟨hj,sub,_⟩ := mem_chain.mp a
  refine ⟨j,hj,⟨sub (mem_singleton_self _),?_⟩,
    h.frame.date.by_index (p := .raw x) (by trivial) a mem (min'_le _ _ mem),?_⟩
  · intro p mp hx
    have m : p ∈ h.family.chain k (.raw x) := mem_chain.mpr
      ⟨(h.mem_children.mp mp).1,singleton_subset_iff.mpr hx,by simp⟩
    exact (h.before hj mp).not_ge (min'_le _ _ m)
  rw [start_raw,cursor_nonempty non]

theorem first_cut (hi : h.family.keep k i) (mx : h.exposedHere i x) :
    start h.charts (num x) = h.CutId i := by
  obtain ⟨j,hj,m,sub,eq⟩ := start_inner hi mx.1
  have rev : h.members i ⊆ h.members j := by
    by_contra no
    obtain ⟨p,mp,v⟩ := h.child_of hi hj ⟨sub,no⟩
    exact mx.2 p mp (v m.1)
  obtain rfl := h.frame.date.distinct hj.1 hi.1 (Subset.antisymm sub rev)
  exact eq

theorem parent_inner (hi : h.family.keep k i) (hj : h.family.keep k j)
    (sub : h.members j ⊂ h.members i) :
    ∃ u, h.family.keep k u ∧ j ∈ h.children u ∧ h.members u ⊆ h.members i ∧
      Lift.parent h.charts (h.CutId j) = h.CutId u := by
  have mem : i ∈ h.family.chain k (.wall j) := mem_chain.mpr
    ⟨hi,sub.1,fun e => sub.2 (by rw [GMP.Search.Cuts.Token.wall.inj e])⟩
  have non : (h.family.chain k (.wall j)).Nonempty := ⟨i,mem⟩
  let u := (h.family.chain k (.wall j)).min' non
  have a : u ∈ h.family.chain k (.wall j) := min'_mem _ _
  obtain ⟨hu,s,_⟩ := mem_chain.mp a
  have lt : j < u := h.frame.date.after hj.1 a
  refine ⟨u,hu,h.mem_children.mpr ⟨hj,⟨s,?_⟩,?_⟩,
    h.frame.date.by_index (p := .wall j) hj.1 a mem (min'_le _ _ mem),?_⟩
  · intro rev
    exact lt.ne (h.frame.date.distinct hj.1 hu.1 (Subset.antisymm s rev))
  · intro K mk strict
    obtain ⟨v,hv,e⟩ := (h.frame.date.range_pos _).mp mk
    change h.members v = K at e
    subst K
    have m : v ∈ h.family.chain k (.wall j) := mem_chain.mpr
      ⟨hv,strict.1,fun e => strict.2 (by rw [GMP.Search.Cuts.Token.wall.inj e])⟩
    exact h.frame.date.by_index (p := .wall j) hj.1 a m (min'_le _ _ m)
  rw [Lift.parent,(h.read_cut hj).2,cursor_nonempty non]

theorem parent_bound (h : FrozenChart G s t k a) :
    ∀ i < h.charts.1.size, Lift.parent h.charts i < h.charts.1.size := by
  rw [h.table_size]
  intro d hd
  rcases h.cut_or_blank hd with ⟨i,hi,rfl⟩|a
  · rw [Lift.parent,(h.read_cut hi).2]
    exact cursor_bound h.frame.book.bound _ _
  rw [Lift.parent,a.2]
  exact show 0 < 2*Tree.capacity n m by simp [Tree.capacity]

theorem parent_zero (h : FrozenChart G s t k a) : Lift.parent h.charts 0 = 0 := by
  rcases h.cut_or_blank (show 0 < 2*Tree.capacity n m by simp [Tree.capacity]) with
    ⟨i,hi,e⟩|a
  · exact ((cid_pos h.family k i).ne e).elim
  exact a.2
end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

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

def Direction (h : FrozenChart G s t k a) (i : ℕ) (x : Node n m) (v : ℕ) :=
  (v = 0 ∧ h.exposedHere i x) ∨ ∃ j ∈ h.children i, x ∈ h.members j ∧ v = h.CutId j

structure Aim (h : FrozenChart G s t k a) (i : ℕ) (x : Node n m) (test : ℕ → Bool) : Prop where
  keep : h.family.keep k i
  here : x ∈ h.members i
  above : ∀ j, h.family.keep k j → h.members i ⊆ h.members j → test (h.CutId j) = true
  below : ∀ j, h.family.keep k j → x ∈ h.members j → h.members j ⊂ h.members i →
    test (h.CutId j) ≠ true
  zero : test 0 = true

theorem Aim.upwards (p : Aim h i x test) (d : ℕ) :
    test ((Lift.parent h.charts)^[d] (h.CutId i)) = true := by
  let good (v : ℕ) := v = 0 ∨ ∃ j, h.family.keep k j ∧ h.members i ⊆ h.members j ∧ v = h.CutId j
  have step (v) (ok : good v) : good (Lift.parent h.charts v) := by
    rcases ok with rfl|⟨j,hj,sub,rfl⟩
    · exact .inl (parent_zero h)
    rw [Lift.parent,(h.read_cut hj).2]
    by_cases non : (h.family.chain k (.wall j)).Nonempty
    · obtain ⟨a,g,_⟩ := mem_chain.mp (min'_mem _ non)
      rw [cursor_nonempty non]
      exact .inr ⟨_,a,sub.trans g,rfl⟩
    rw [cursor_blank (not_nonempty_iff_eq_empty.mp non)]
    exact .inl rfl
  have z : good ((Lift.parent h.charts)^[d] (h.CutId i)) := by
    induction d with
    | zero => exact .inr ⟨i,p.keep,Subset.rfl,rfl⟩
    | succ d ih => rw [iterate_succ_apply']; exact step _ ih
  rcases z with e|⟨j,hj,sub,e⟩
  · rw [e,p.zero]
  rw [e,p.above j hj sub]

theorem Aim.from_child (p : Aim h i x test) (hj : h.family.keep k j)
    (mx : x ∈ h.members j) (sub : h.members j ⊆ h.members i) :
    ∃ d, d ≤ i ∧ Lift.Boundary (Lift.parent h.charts) test (h.CutId j) (h.CutId i) d ∧
      (d = 0 → j = i) ∧
      (0 < d → Direction h i x ((Lift.parent h.charts)^[d-1] (h.CutId j))) := by
  suffices all : ∀ z, i-j ≤ z →
      ∃ d, d ≤ z ∧ Lift.Boundary (Lift.parent h.charts) test (h.CutId j) (h.CutId i) d ∧
        (d = 0 → j = i) ∧
        (0 < d → Direction h i x ((Lift.parent h.charts)^[d-1] (h.CutId j))) from
    all i (Nat.sub_le _ _)
  intro z
  induction z using Nat.strong_induction_on generalizing j with
  | h z ih =>
    intro limit
    by_cases rev : h.members i ⊆ h.members j
    · obtain rfl := h.frame.date.distinct hj.1 p.keep.1 (Subset.antisymm sub rev)
      exact ⟨0,Nat.zero_le _,⟨rfl,fun u => iff_of_true (p.upwards u) (Nat.zero_le _)⟩,
        fun _ => rfl,fun gt => (Nat.lt_irrefl _ gt).elim⟩
    have strict : h.members j ⊂ h.members i := ⟨sub,rev⟩
    have lt : j < i := h.frame.date.order _ hj.1 _ p.keep.1 (fun e => rev (by rw [e])) sub
    obtain ⟨u,hu,child,inside,e⟩ := parent_inner p.keep hj strict
    have up := h.before hu child
    obtain ⟨d,le,b,first,last⟩ := ih (i-u) (by omega) hu ((h.mem_children.mp child).2.1.1 mx)
      inside le_rfl
    rw [← e] at b last
    refine ⟨d+1,by omega,b.succ (p.below _ hj mx strict),by simp,?_⟩
    intro _
    rw [Nat.add_sub_cancel]
    cases d with
    | zero =>
      obtain rfl := first rfl
      exact .inr ⟨_,child,mx,rfl⟩
    | succ d =>
      rw [iterate_succ_apply]
      exact last (Nat.succ_pos d)

def find (c : Ancestry.Charts) (H : ℕ) (table : Sparse) (test : ℕ → Bool) (x : ℕ) :=
  Lift.locate (Lift.parent c) test c.1.size H table (start c x)

theorem Aim.spec (p : Aim h i x test)
    (std : Lift.Standard (Lift.parent h.charts) h.charts.1.size H table)
    (cap : Tree.capacity n m ≤ 2^H) :
    (find h.charts H table test (num x)).1 = h.CutId i ∧
      Direction h i x (find h.charts H table test (num x)).2 := by
  obtain ⟨j,hj,m,sub,eq⟩ := start_inner p.keep p.here
  obtain ⟨d,le,b,first,last⟩ := p.from_child hj m.1 sub
  have limit : d ≤ 2^H := le.trans (p.keep.1.le.trans (h.frame.book.bound.le.trans cap))
  have lt : h.CutId j < h.charts.1.size := by rw [h.table_size]; exact h.cut_lt hj
  rw [find,eq,b.answer std lt limit]
  refine ⟨rfl,?_⟩
  by_cases e : d = 0
  · obtain rfl := first e
    exact .inl ⟨ite_eq_left e,m⟩
  rw [ite_eq_right e]
  exact last (Nat.pos_of_ne_zero e)
end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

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

def contains (c : Ancestry.Charts) (x i : ℕ) : Bool :=
  let r := (Ancestry.raw c x).rank
  let u := Ancestry.cut c i
  if i = 0 then true else if u.start ≤ r then decide (r < u.stop) else false

theorem contains_iff (hi : h.family.keep k i) (x : Node n m) :
    contains h.charts (num x) (h.CutId i) = true ↔ x ∈ h.members i := by
  rw [← h.contains_raw hi x]
  unfold contains GMP.Panels.Cuts.Within
  simp only [ite_eq_right (cid_pos h.family k i).ne']
  split <;> simp_all

def junction (c : Ancestry.Charts) (H : ℕ) (table : Sparse) (x y : ℕ) :=
  find c H table (contains c x) y

theorem aim_junction (p : h.Junction i x y j) :
    Aim h j y (contains h.charts (num x)) where
  keep := p.keep
  here := p.meet.2.1
  above _ hu sub := (contains_iff hu x).mpr (sub p.meet.1)
  below _ hu my proper e := proper.2 (p.least hu ((contains_iff hu x).mp e) my)
  zero := rfl

structure Jumps (h : FrozenChart G s t k a) (H : ℕ) (table : Sparse) : Prop where
  standard : Lift.Standard (Lift.parent h.charts) h.charts.1.size H table
  cover : Tree.capacity n m ≤ 2^H

theorem Jumps.meet (st : Jumps h H table) (p : h.Junction i x y j) :
    (junction h.charts H table (num x) (num y)).1 = h.CutId j ∧
    Direction h j y (junction h.charts H table (num x) (num y)).2 :=
  (aim_junction p).spec st.standard st.cover

theorem Direction.zero {u : ℕ} (m : Direction h i x u) (direct : h.exposedHere i x) :
    u = 0 := by
  rcases m with c|⟨j,m,hx,_⟩
  · exact c.1
  exact (direct.2 j m hx).elim

theorem Direction.child {u : ℕ} (m : Direction h i x u)
    (c : j ∈ h.children i) (hx : x ∈ h.members j) : u = h.CutId j := by
  rcases m with ⟨_,direct⟩|⟨p,t,hy,rfl⟩
  · exact (direct.2 j c hx).elim
  by_cases eq : p = j
  · rw [eq]
  exact (disjoint_left.mp (h.child_disjoint t c eq) hy hx).elim

theorem Jumps.junction_exists (st : Jumps h H table) (hi : h.family.keep k i)
    (mx : x ∈ h.members i) (my : y ∈ h.members i) :
    ∃ j, h.Junction i x y j ∧
      (junction h.charts H table (num x) (num y)).1 = h.CutId j ∧
      Direction h j y (junction h.charts H table (num x) (num y)).2 := by
  obtain ⟨j,p⟩ := h.junction_exists hi mx my
  exact ⟨j,p,st.meet p⟩
end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

def parentFormula : Formula Bit (fun z : Ancestry.Charts × ℕ => Lift.parent z.1 z.2) := by
  unfold Lift.parent Ancestry.cut Ancestry.CutAt.parent Ancestry.CutAt.blank
  fixed_formula

def startFormula : Formula Bit (fun z : Ancestry.Charts × ℕ => start z.1 z.2) := by
  unfold start Ancestry.raw Ancestry.RawAt.smallest Ancestry.RawAt.blank
  fixed_formula

def containsFormula : Formula Bit (fun z : Ancestry.Charts × ℕ × ℕ => contains z.1 z.2.1 z.2.2) := by
  unfold contains Ancestry.raw Ancestry.RawAt.rank Ancestry.RawAt.blank
    Ancestry.cut Ancestry.CutAt.start Ancestry.CutAt.stop Ancestry.CutAt.blank
  fixed_formula

def findCode (chart : View Bit c) (data : View Bit T) (height : Code w H) (small : Poly w H)
    (ok : Code (fun z : X × ℕ => w z.1) (fun z => test z.1 z.2)) (point : Code w u) :
    Code w (fun x => find (c x) (H x) (T x) (test x) (u x)) := by
  let pair : View Bit (fun z : X × ℕ => (c z.1,z.2)) := .pair (.comp (.fst .arg) chart) (.snd .arg)
  let sz := Code.fixed w (Formula.focus chart Lift.sizeFormula)
  let parent := Formula.focus pair parentFormula
  let name := point.after (Formula.focus pair startFormula)
  exact Lift.locator sz height small data (f := fun x => Lift.parent (c x)) parent ok name

def junctionCode (chart : View Bit c) (data : View Bit T) (height : Code w H) (small : Poly w H)
    (a : Code w u) (b : Code w v) :
    Code w (fun x => junction (c x) (H x) (T x) (u x) (v x)) := by
  let query : View Bit (fun z : (X × ℕ) × ℕ => (c z.1.1,z.2,z.1.2)) :=
    .pair (.comp (.fst (.fst .arg)) chart) (.pair (.snd .arg) (.snd (.fst .arg)))
  exact findCode chart data height small (test := fun x => contains (c x) (u x))
    ((a.left ℕ).after (.focus query containsFormula)) b
end GMP.Panels.Thick.Navigation
