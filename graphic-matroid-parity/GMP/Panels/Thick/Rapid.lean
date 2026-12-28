import GMP.Panels.Thick.Static
import GMP.Panels.Thick.Maxima

/-!
# A constant-time junction test for any two members of a shell

Between the two positions in depth-first order, choose the closing
event with the earliest opening. If the closing interval contains
the left point its parent is the junction. Otherwise use the smallest
interval containing that point.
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


open Ancestry

def orderAt (c : Charts) (x : ℕ) := (raw c x).rank

def threshold (n r : ℕ) := (n-r)*n

def weightAt (n : ℕ) (b : CutAt) :=
  if b.parent = 0 then 0 else Grid.mix (n-b.start) b.parent n

def event (n : ℕ) (c : Charts) (i : ℕ) := ((cut c i).stop,weightAt n (cut c i))

def atEnd (n : ℕ) (c : Charts) := batch n (event n c) c.1.size

theorem stop_inj (hi : i < 2*Tree.capacity n m) (hj : j < 2*Tree.capacity n m)
    (eq : (cut h.charts i).stop = (cut h.charts j).stop) : i = j := by
  rw [(h.charts_ready.cut_info hi).2.2.2.2,(h.charts_ready.cut_info hj).2.2.2.2] at eq
  have a := at_time (t := (false,i)) (F := h.fits.tree) (h.fits.cut_valid hi) eq
  have b := at_time (t := (false,j)) (F := h.fits.tree) (h.fits.cut_valid hj)
    (rfl : h.fits.tree.stop j = _)
  exact congrArg Prod.snd (Option.some.inj (a.symm.trans b))

theorem slot_lt (hi : h.family.keep k i) :
    (cut h.charts (h.CutId i)).stop < span n m :=
  (h.charts_ready.bounds (h.cut_lt hi)).2.trans (by
    change 6*Tree.capacity n m < span n m
    have := span_chart n m
    omega)

theorem open_lt (hi : h.family.keep k i) :
    (cut h.charts (h.CutId i)).start < span n m :=
  (h.charts_ready.bounds (h.cut_lt hi)).1.trans (slot_lt hi)

theorem point_lt (h : FrozenChart G s t k a) (x : Node n m) :
    orderAt h.charts (num x) < span n m :=
  (h.charts_ready.rank_lt (GMP.Search.Names.bound x)).trans (by
    change 6*Tree.capacity n m < span n m
    have := span_chart n m
    omega)

theorem parent_lt (hi : h.family.keep k i) :
    (cut h.charts (h.CutId i)).parent < span n m := by
  have lt : (cut h.charts (h.CutId i)).parent < h.charts.1.size :=
    parent_bound h _ (by rw [h.table_size]; exact h.cut_lt hi)
  rw [h.table_size] at lt
  have := span_chart n m
  omega

theorem event_eq (hi : h.family.keep k i) :
    (atEnd (span n m) h.charts).value (cut h.charts (h.CutId i)).stop =
      weightAt (span n m) (cut h.charts (h.CutId i)) := by
  have lim : h.CutId i < h.charts.1.size := by rw [h.table_size]; exact h.cut_lt hi
  apply batch_eq (slot_lt hi) _ ⟨h.CutId i,lim,rfl⟩
  intro z l p
  rw [h.table_size] at l
  rw [stop_inj l (h.cut_lt hi) p]
  rfl

theorem event_of (lt : d < span n m) (ne : (atEnd (span n m) h.charts).value d ≠ 0) :
    ∃ i, h.family.keep k i ∧ (cut h.charts (h.CutId i)).stop = d := by
  let P (v : ℕ) := v = 0 ∨ ∃ i, h.family.keep k i ∧ (cut h.charts (h.CutId i)).stop = d
  have result := batch_mem (row := event (span n m) h.charts) (l := h.charts.1.size) lt P
  have ok : ∀ u < h.charts.1.size, (event (span n m) h.charts u).1 = d →
      P (event (span n m) h.charts u).2 := by
    intro u l hit
    rw [h.table_size] at l
    rcases h.cut_or_blank l with ⟨i,hi,rfl⟩|off
    · exact .inr ⟨i,hi,hit⟩
    left
    exact ite_eq_left off.2
  exact ((result ok).resolve_right fun f => ne f.1).resolve_left ne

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


open Ancestry

def boundary (h : FrozenChart G s t k a) (i : ℕ) := cut h.charts (h.CutId i)

structure Between (h : FrozenChart G s t k a) (i : ℕ) (x y : Node n m) (j : ℕ) : Prop where
  valid : h.family.keep k j
  strict : h.members j ⊂ h.members i
  hit : x ∈ h.members j
  miss : y ∉ h.members j

theorem Between.range (p : Between h j x y d)
    (ord : orderAt h.charts (num x) ≤ orderAt h.charts (num y)) :
    orderAt h.charts (num x) < (boundary h d).stop ∧
      (boundary h d).stop ≤ orderAt h.charts (num y) := by
  obtain ⟨l,r⟩ := (h.contains_raw p.valid x).mpr p.hit
  exact ⟨r,le_of_not_gt (fun e => p.miss ((h.contains_raw p.valid y).mp ⟨l.trans ord,e⟩))⟩

theorem Between.parent (p : Between h i x y d) (hi : h.family.keep k i) :
    (cut h.charts (h.CutId d)).parent ≠ 0 := by
  obtain ⟨u,_,_,_,eq⟩ := parent_inner hi p.valid p.strict
  exact ne_of_eq_of_ne eq (cid_pos _ _ _).ne'

theorem Between.height (p : Between h i x y d) (hi : h.family.keep k i) :
    threshold (span n m) (orderAt h.charts (num x)) ≤
      (atEnd (span n m) h.charts).value (boundary h d).stop := by
  rw [boundary,event_eq p.valid,weightAt,ite_eq_right (p.parent hi)]
  apply le_trans _ (Nat.le_add_right _ _)
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left ((h.contains_raw p.valid x).mpr p.hit).1 _)

theorem Between.larger (p : Between h i x y d) (hi : h.family.keep k i)
    {v : ℕ} (r : Between h i x y v) (lt : h.members d ⊂ h.members v) :
    (atEnd (span n m) h.charts).value (boundary h d).stop <
      (atEnd (span n m) h.charts).value (boundary h v).stop := by
  have left := (h.contains_wall r.valid p.valid).mpr lt.1
  have ne : (boundary h v).start ≠ (boundary h d).start := fun e =>
    lt.2 ((h.contains_wall p.valid r.valid).mp
      ⟨le_of_eq e.symm,e.trans_lt (h.charts_ready.bounds (h.cut_lt p.valid)).1⟩)
  have lt' : (boundary h v).start < (boundary h d).start := lt_of_le_of_ne left.1 ne
  have bd : (boundary h d).start < span n m := open_lt p.valid
  rw [boundary,boundary,event_eq p.valid,event_eq r.valid,weightAt,weightAt,
    ite_eq_right (p.parent hi),ite_eq_right (r.parent hi)]
  apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
  exact Grid.mix_lt (by unfold boundary at lt' bd; omega) (parent_lt p.valid)

theorem choose_between (p : h.Junction i x y j)
    (lt : orderAt h.charts (num x) < d) (le : d ≤ orderAt h.charts (num y))
    (high : threshold (span n m) (orderAt h.charts (num x)) ≤
      (atEnd (span n m) h.charts).value d) :
    ∃ u, Between h j x y u ∧ (boundary h u).stop = d := by
  have bd := point_lt h x
  have pos : 0 < (atEnd (span n m) h.charts).value d :=
    (Nat.mul_pos (Nat.sub_pos_of_lt bd) (Nat.lt_of_le_of_lt (Nat.zero_le _) bd)).trans_le high
  obtain ⟨u,hu,rfl⟩ := event_of (le.trans_lt (point_lt h y)) pos.ne'
  have l : (boundary h u).start ≤ orderAt h.charts (num x) := by
    by_contra! e
    rw [event_eq hu,weightAt] at high
    rw [event_eq hu,weightAt] at pos
    split at high
    next a =>
      rw [ite_eq_left a] at pos
      exact (Nat.lt_irrefl _ pos).elim
    exact high.not_gt (Grid.mix_lt (by unfold boundary at e; omega) (parent_lt hu))
  have mx := (h.contains_raw hu x).mp ⟨l,lt⟩
  have my : y ∉ h.members u := fun b => le.not_gt ((h.contains_raw hu y).mpr b).2
  have no : ¬ h.members j ⊆ h.members u := fun sub => my (sub p.meet.2.1)
  have sub := (h.laminar _ (h.pos p.keep) _ (h.pos hu) _ p.meet.1 mx).resolve_left no
  exact ⟨u,⟨hu,⟨sub,no⟩,mx,my⟩,rfl⟩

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


open Ancestry

def ranges (n H : ℕ) (c : Charts) := Maxima.prepare (atEnd n c) n H

def middle (c : Charts) (t : Maxima.Table) (n x y : ℕ) :=
  let l := orderAt c x
  let r := orderAt c y
  if l < r then Maxima.get t n (l+1) (r+1) else 0

def earlier (c : Charts) (t : Maxima.Table) (n x y : ℕ) :=
  let score := middle c t n x y
  if threshold n (orderAt c x) ≤ score then score % n else start c x

def rapid (c : Charts) (t : Maxima.Table) (n x y : ℕ) :=
  if orderAt c x ≤ orderAt c y then earlier c t n x y else earlier c t n y x

def middleOf (h : FrozenChart G s t k a) (x y : Node n m) :=
  middle h.charts (ranges (span n m) (depth n) h.charts) (span n m) (num x) (num y)

attribute [local irreducible] Maxima.get atEnd

theorem middle_high (sh : Budget.Shape n m k)
    (ord : orderAt h.charts (num x) ≤ orderAt h.charts (num y))
    (b : Between h j x y d) :
    (atEnd (span n m) h.charts).value (boundary h d).stop ≤ middleOf h x y := by
  obtain ⟨l,r⟩ := b.range ord
  have lt := l.trans_le r
  rw [middleOf,middle,ite_eq_left lt]
  exact (Maxima.precise (atEnd (span n m) h.charts) (Cap sh) (Nat.add_lt_add_right lt 1) (point_lt h y)).high _ l
    (Nat.lt_succ_of_le r)

theorem middle_found (sh : Budget.Shape n m k) (p : h.Junction i x y j)
    (enough : threshold (span n m) (orderAt h.charts (num x)) ≤ middleOf h x y) :
    ∃ d, Between h j x y d ∧
      (atEnd (span n m) h.charts).value (boundary h d).stop = middleOf h x y := by
  have bd := point_lt h x
  have pos : 0 < threshold (span n m) (orderAt h.charts (num x)) :=
    Nat.mul_pos (Nat.sub_pos_of_lt bd) ((Nat.zero_le _).trans_lt bd)
  rw [middleOf,middle] at enough ⊢
  by_cases lt : orderAt h.charts (num x) < orderAt h.charts (num y)
  · rw [ite_eq_left lt] at enough ⊢
    obtain ⟨u,l,r,e⟩ := (Maxima.precise (atEnd (span n m) h.charts) (Cap sh)
      (Nat.add_lt_add_right lt 1) (point_lt h y)).some
    obtain ⟨d,b,rfl⟩ := choose_between p l (Nat.le_of_lt_succ r) (enough.trans_eq e.symm)
    exact ⟨d,b,e⟩
  rw [ite_eq_right lt] at enough
  exact (pos.not_ge enough).elim

theorem middle_value (sh : Budget.Shape n m k) (p : h.Junction i x y j)
    (ord : orderAt h.charts (num x) ≤ orderAt h.charts (num y))
    (enough : threshold (span n m) (orderAt h.charts (num x)) ≤ middleOf h x y) :
    middleOf h x y % span n m = h.CutId j := by
  obtain ⟨d,b,eq⟩ := middle_found sh p enough
  obtain ⟨v,hv,child,sub,pa⟩ := parent_inner p.keep b.valid b.strict
  have rev : h.members j ⊆ h.members v := by
    by_contra no
    have hit := (h.mem_children.mp child).2.1.1 b.hit
    have r : Between h j x y v := ⟨hv,⟨sub,no⟩,hit,fun my => no (p.least hv hit my)⟩
    exact (middle_high sh ord r).not_gt
      (eq.symm.trans_lt (b.larger p.keep r (h.mem_children.mp child).2.1))
  obtain rfl := h.frame.date.distinct hv.1 p.keep.1 (Subset.antisymm sub rev)
  rw [← eq,boundary,event_eq b.valid,weightAt,ite_eq_right (b.parent p.keep),Grid.mix,
    Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (parent_lt b.valid)]
  exact pa

theorem earlier_value (sh : Budget.Shape n m k) (p : h.Junction i x y j)
    (ord : orderAt h.charts (num x) ≤ orderAt h.charts (num y)) :
    earlier h.charts (ranges (span n m) (depth n) h.charts)
      (span n m) (num x) (num y) = h.CutId j := by
  simp only [earlier]
  split
  next enough => exact middle_value sh p ord enough
  next bare =>
    refine first_cut p.keep ⟨p.meet.1,?_⟩
    intro d md hd
    obtain ⟨valid,lt,_⟩ := h.mem_children.mp md
    have b : Between h j x y d := ⟨valid,lt,hd,p.meet.2.2 d md hd⟩
    exact bare ((b.height p.keep).trans (middle_high sh ord b))

theorem rapid_value (sh : Budget.Shape n m k) (p : h.Junction i x y j) :
    rapid h.charts (ranges (span n m) (depth n) h.charts)
      (span n m) (num x) (num y) = h.CutId j := by
  unfold rapid
  split
  next le => exact earlier_value sh p le
  next lt => exact earlier_value sh (i := i) ⟨p.keep,p.sub,direct_swap p.meet⟩ (le_of_not_ge lt)

end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}


open Ancestry

def eventCode : Formula Bit (fun z : Charts × ℕ × ℕ => event z.2.1 z.1 z.2.2) := by
  unfold event weightAt Grid.mix
  unfold cut CutAt.stop CutAt.start CutAt.parent CutAt.blank
  fixed_formula

def rapidIndex (z : (Charts × Maxima.Table) × ℕ × ℕ × ℕ) :=
  rapid z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2

def earlierIndex (z : (Charts × Maxima.Table) × ℕ × ℕ × ℕ) :=
  earlier z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2

def orderCode : Formula Bit (fun z : Charts × ℕ => orderAt z.1 z.2) := by
  unfold orderAt Ancestry.raw RawAt.rank RawAt.blank
  fixed_formula

def earlierCode : Formula Bit earlierIndex := by
  change Formula Bit (fun z : (Charts × Maxima.Table) × ℕ × ℕ × ℕ =>
    let n := z.2.1
    let l := orderAt z.1.1 z.2.2.1
    let r := orderAt z.1.1 z.2.2.2
    let a := l+1
    let b := r+1
    let v := if l < r then Maxima.inspect (z.1.2,n,a,b) else 0
    if (n-l)*n ≤ v then v % n else start z.1.1 z.2.2.1)
  unfold orderAt start Ancestry.raw RawAt.rank RawAt.smallest RawAt.blank
  fixed_formula [Maxima.inspectCode]

def rapidCode : Formula Bit rapidIndex := by
  change Formula Bit (fun z : (Charts × Maxima.Table) × ℕ × ℕ × ℕ =>
    if orderAt z.1.1 z.2.2.1 ≤ orderAt z.1.1 z.2.2.2 then earlierIndex z
    else earlierIndex (z.1,z.2.1,z.2.2.2,z.2.2.1))
  unfold orderAt Ancestry.raw RawAt.rank RawAt.blank
  fixed_formula [earlierCode]

end GMP.Panels.Thick.Navigation
