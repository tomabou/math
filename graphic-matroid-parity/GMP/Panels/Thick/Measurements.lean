import GMP.Panels.Thick.Tables
import GMP.Panels.Thick.Linear
import GMP.Panels.Thick.Elect

/-!
# Counting in a group and computing its reader

Count one endpoint of each selected pair in retained descendant cuts.
The prefix table and reader election take time polynomial in the width
per selected pair.
-/

namespace GMP.Panels.Thick.Grid

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}



def counts (h n : ℕ) (f : ℕ → ℕ) (m : ℕ) :=
  Micro.sweep (fun i s => insert h n 0 (f i) 0 s) (blank (space h n)) m

def prefixAt (h n : ℕ) (s : Sparse) (x : ℕ) := query h n 0 x 1 s

def interval (h n : ℕ) (s : Sparse) (x y : ℕ) := prefixAt h n s y - prefixAt h n s x

theorem counts_size (h n : ℕ) (f : ℕ → ℕ) (m : ℕ) : (counts h n f m).size = space h n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [counts,Micro.sweep,insert_size]; exact ih

theorem prefix_value {f : ℕ → ℕ} (valid : ∀ i < m, f i < n) (ht : n ≤ 2^h)
    (large : 1 < n) (ok : x < n) :
    prefixAt h n (counts h n f m) x = ∑ j ∈ range m, if f j < x then 1 else 0 := by
  induction m with
  | zero =>
    rw [prefixAt,counts,Micro.sweep,empty,sum_range_zero]
  | succ m ih =>
    have room : space h n ≤ (counts h n f m).size := (counts_size _ _ _ _).ge
    have pos := Nat.zero_lt_of_lt large
    change query h n 0 x 1 (insert h n 0 (f m) 0 (counts h n f m)) = _
    rw [query_insert room ⟨pos,valid m (by omega),pos⟩ ⟨pos,ok,large⟩ ht,
      sum_range_succ]
    simp only [Nat.zero_lt_succ,and_true,true_and]
    exact congrArg (· + _) (ih (fun i hi => valid i (by omega)))

theorem interval_value {f : ℕ → ℕ} (valid : ∀ i < m, f i < n) (ht : n ≤ 2^h)
    (large : 1 < n) (xy : x ≤ y) (ok : y < n) :
    interval h n (counts h n f m) x y =
      ∑ i : Fin m, if x ≤ f i.val ∧ f i.val < y then 1 else 0 := by
  rw [interval,prefix_value valid ht large ok,prefix_value valid ht large (xy.trans_lt ok)]
  have eq : (∑ j ∈ range m, if f j < y then 1 else 0) =
      (∑ j ∈ range m, if x ≤ f j ∧ f j < y then 1 else 0) +
      (∑ j ∈ range m, if f j < x then 1 else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> omega
  rw [eq,Nat.add_sub_cancel]
  exact (Fin.sum_univ_eq_sum_range (fun i => if x ≤ f i ∧ f i < y then 1 else 0) m).symm

end GMP.Panels.Thick.Grid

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


open Ancestry Decoder

variable {X : Array ℕ} {Y : Array Bit} {E₁ : Schedule X.size Q}

def marked (c : Charts) (X : Array ℕ) (i : ℕ) :=
  orderAt c (2*(X[i]?.getD 0)+1)

def counter (c : Charts) (H N : ℕ) (X : Array ℕ) :=
  Grid.counts H N (marked c X) X.size

def loadOf (c : Charts) (H N : ℕ) (a : Sparse) (j : ℕ) :=
  let r := cut c j
  r.base + Grid.interval H N a r.start r.stop

theorem marked_eq (h : FrozenChart G s t k a) (read : Encodes X (Fin.val ∘ E₁.id))
    (p : Fin X.size) :
    marked h.charts X p.val = orderAt h.charts (num (n := n) (.inl (E₁.id p,false))) := by
  rw [marked,read.2]
  rfl

theorem count_spec (sh : Budget.Shape n m k) (hi : h.family.keep k i)
    (recX : Recorded Q X) :
    loadOf h.charts (depth n) (span n m)
      (counter h.charts (depth n) (span n m) X) (h.CutId i) = h.target i Q := by
  obtain ⟨E,read⟩ := recX.schedule
  have inside (j) (lt : j < X.size) : marked h.charts X j < span n m := by
    rw [show marked h.charts X j = _ from marked_eq h read ⟨j,lt⟩]
    exact point_lt _ _
  have cap := span_chart n m
  have ge : 1 < span n m := by omega
  have ord := (h.charts_ready.bounds (h.cut_lt hi)).1
  simp only [loadOf,counter,Grid.interval_value inside (Cap sh) ge ord.le (slot_lt hi),
    (h.read_cut hi).1,FrozenChart.target]
  congr 1
  have eq : Q ∩ h.pairs i = Q.filter (fun p => p ∈ h.pairs i) := by ext; simp
  rw [eq,Finset.card_filter]
  refine sum_bij (fun j _ => E.id j) (fun j _ => (E.all _).mpr ⟨j,rfl⟩)
    (fun _ _ _ _ e => E.inj e) ?_ ?_
  · intro b mb
    obtain ⟨j,rfl⟩ := (E.all _).mp mb
    exact ⟨j,mem_univ _,rfl⟩
  intro j _
  rw [marked_eq h read]
  have ok := (h.contains_raw hi (.inl (E.id j,false))).trans (h.endpoint hi.1 _ _).symm
  exact if_congr ok rfl rfl

theorem inside_count (sh : Budget.Shape n m k) (hj : h.family.keep k j)
    (sub : h.members j ⊆ h.members i) (recX : Recorded (Q ∩ h.pairs i) X) :
    loadOf h.charts (depth n) (span n m)
      (counter h.charts (depth n) (span n m) X) (h.CutId j) = h.target j Q := by
  rw [count_spec sh hj recX,FrozenChart.target,FrozenChart.target,inter_assoc,
    inter_eq_right.mpr (h.pair_subset sub)]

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


open Ancestry Decoder

def surrounds (c : Charts) (i j : ℕ) :=
  let x := (cut c i).start
  let u := cut c j
  if u.start ≤ x then decide (x < u.stop) else false

def rising (c : Charts) (H N : ℕ) (a : Sparse) (I goal j : ℕ) :=
  if j = 0 then true
  else if surrounds c I j then true else decide (goal ≤ loadOf c H N a j)

def supplied (z : Trail.Source) (H N : ℕ) (jumper cnt : Sparse)
    (I goal : ℕ) (X : Array ℕ) (Y : Array Bit) :=
  (voters (castVote z H jumper (rising z.2.2 H N cnt I goal) X Y) (2*X.size)).2.2

theorem surrounds_iff (hi : h.family.keep k i) (hj : h.family.keep k j) :
    surrounds h.charts (h.CutId i) (h.CutId j) = true ↔ h.members i ⊆ h.members j := by
  rw [← h.contains_wall hj hi]
  unfold surrounds GMP.Panels.Cuts.Within
  simp only
  split <;> simp_all

variable {X : Array ℕ} {Y : Array Bit}

theorem rising_gate (sh : Budget.Shape n m k) (hi : h.family.keep k i)
    (read : Recorded (Q ∩ h.pairs i) X) :
    Gate h i Q (rising h.charts (depth n) (span n m)
      (counter h.charts (depth n) (span n m) X) (h.CutId i) (h.target i Q)) := by
  refine ⟨by simp [rising],?_,?_⟩
  · intro j hj sub
    simp [rising,(surrounds_iff hi hj).mpr sub]
  intro j hj sub
  simp only [rising,ite_eq_right (cid_pos h.family k j).ne',
    ite_eq_right (mt (surrounds_iff hi hj).mp sub.2),inside_count sh hj sub.1 read,
    decide_eq_true_eq]

theorem supplied_ok (sh : Budget.Shape n m k) (hi : h.family.keep k i)
    (lit : h.Illuminated Q) (active : h.used Q i)
    (jump : Jumps h (depth n) table) (read : Recorded (Q ∩ h.pairs i) X)
    (beta : Beta h i Q X Y) :
    ∃ x, h.Readable i Q x ∧ supplied (Trail.source h) (depth n) (span n m) table
      (counter h.charts (depth n) (span n m) X) (h.CutId i) (h.target i Q) X Y = num x := by
  obtain ⟨x,vis⟩ := lit.exits i hi active
  have wit := h.witness hi (h.visible_iff.mp vis).1
  exact winner (election hi wit read beta jump (rising_gate sh hi read)) lit hi active

end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Grid

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}



section
variable {w h n m x y : X → ℕ} {p : X → ℕ → ℕ} {s : X → Sparse}

def countsCode (height : Code w h) (small : Poly w h) (size : Code w n) (len : Code w m)
    (point : Code (fun z : X × ℕ => w z.1) (fun z => p z.1 z.2)) :
    Linear w m (fun z => counts (h z) (n z) (p z) (m z)) := by
  let shape := height.both size
  let cap := shape.map (g := fun z => space z.1 z.2) (by unfold space; fixed_formula)
  let domain := (shape.left ℕ).both ((Code.number _ 0).both (point.both (.number _ 0)))
  exact Linear.build (Linear.reserve cap) len
    (update domain (small.change Prod.fst (fun _ => le_rfl)))

def prefixCode (height : Code w h) (small : Poly w h) (size : Code w n)
    (data : View Bit s) (i : Code w x) : Code w (fun z => prefixAt (h z) (n z) (s z) (x z)) :=
  lookup data ((height.both size).both ((Code.number _ 0).both (i.both (.number _ 1)))) small

def intervalCode (height : Code w h) (small : Poly w h) (size : Code w n)
    (data : View Bit s) (i : Code w x) (j : Code w y) :
    Code w (fun z => interval (h z) (n z) (s z) (x z) (y z)) :=
  (prefixCode height small size data j).sub (prefixCode height small size data i)

end

end GMP.Panels.Thick.Grid

namespace GMP.Panels.Thick.Navigation

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}


open Ancestry

variable {A : X → Array ℕ} {B : X → Array Bit} {R : X → Sparse} {L : X → Trail.Source}

def wallCode (chart : View Bit c) (j : Code w u) :
    Code w (fun x => cut (c x) (u x)) := by
  let f : Formula Bit (fun p : Charts × ℕ => cut p.1 p.2) := by
    unfold cut CutAt.blank
    fixed_formula
  exact j.after (Formula.focus (h := fun z : X × ℕ => (c z.1,z.2))
    (.pair (.comp (.fst .arg) chart) (.snd .arg)) f)

def counterCode (height : Code w H) (small : Poly w H) (size : Code w n)
    (chart : View Bit c) (pts : View Bit A) :
    Linear w (fun z => (A z).size) (fun z => counter (c z) (H z) (n z) (A z)) := by
  let point : Formula Bit (fun p : Charts × Array ℕ × ℕ => marked p.1 p.2.1 p.2.2) := by
    unfold marked orderAt Ancestry.raw RawAt.rank RawAt.blank
    fixed_formula
  let field : View Bit (fun z : X × ℕ => (c z.1,A z.1,z.2)) :=
    .pair (.comp (.fst .arg) chart) (.pair (.comp (.fst .arg) pts) (.snd .arg))
  let act := Formula.focus field point
  exact Grid.countsCode (p := fun z => marked (c z) (A z)) height small size
    (.fixed _ (.length pts)) (.fixed _ act)

def loadCode (height : Code w H) (small : Poly w H) (size : Code w n)
    (chart : View Bit c) (data : View Bit R) (j : Code w u) :
    Code w (fun z => loadOf (c z) (H z) (n z) (R z) (u z)) := by
  let p := wallCode chart j
  let lo := p.map (g := CutAt.start) (by unfold CutAt.start; fixed_formula)
  let hi := p.map (g := CutAt.stop) (by unfold CutAt.stop; fixed_formula)
  let origin := p.map (g := CutAt.base) (by unfold CutAt.base; fixed_formula)
  exact origin.add (Grid.intervalCode height small size data lo hi)

variable {d : X → ℕ}

def risingCode (height : Code w H) (small : Poly w H) (size : Code w n)
    (chart : View Bit c) (data : View Bit R) (cutId : Code w u) (goal : Code w v)
    (j : Code w d) : Code w (fun z => rising (c z) (H z) (n z) (R z) (u z) (v z) (d z)) := by
  let rule : Formula Bit (fun p : Charts × ℕ × ℕ × ℕ × ℕ =>
      if p.2.2.2.1 = 0 then true
      else if surrounds p.1 p.2.1 p.2.2.2.1 then true else decide (p.2.2.1 ≤ p.2.2.2.2)) := by
    unfold surrounds cut CutAt.start CutAt.stop CutAt.blank
    fixed_formula
  let arg := cutId.both (goal.both (j.both (loadCode height small size chart data j)))
  exact arg.after (.focus (h := fun z : X × ℕ × ℕ × ℕ × ℕ => (c z.1,z.2))
    (.pair (.comp (.fst .arg) chart) (.snd .arg)) rule)

end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}


def fieldOne : Formula Bit (fun z : Bit => decide (z = 1)) := by
  let a : Formula Bit (fun z : Bit => decide (z = 0)) := .lift (.isZero .arg)
  refine ⟨a.neg.run,a.neg.check,?_⟩
  intro x
  rw [a.neg.value]
  by_cases z : x = 0
  · simp [z]
  rw [Pf.nonzero _ z]
  simp

def entryCode : Formula Bit (fun p : Array ℕ × ℕ => vertex p.1 p.2) := by
  unfold vertex
  fixed_formula

def ageCode : Formula Bit (fun p : Trail.Source × ℕ => age p.1 p.2) := by
  unfold age
  fixed_formula [GMP.Trail.packet_code]

variable {A : X → Array ℕ} {B : X → Array Bit} {R : X → Sparse} {L : X → Trail.Source}

def pollCode (height : Code w H) (small : Poly w H)
    (src : View Bit L) (jump : View Bit T)
    (rule : Code (fun z : X × ℕ => w z.1) (fun z => test z.1 z.2))
    (point : Code w v) :
    Code w (fun x => poll (L x) (H x) (T x) (test x) (v x)) := by
  let chart : View Bit (fun x => (L x).2.2) := .snd (.snd src)
  let node := findCode chart jump height small rule point
  let openAt := (wallCode chart (node.map (g := Prod.fst) (by fixed_formula))).map
    (g := fun r => r.start+1) (by unfold Ancestry.CutAt.start; fixed_formula)
  let level := point.after (Formula.focus (h := fun z : X × ℕ => (L z.1,z.2))
    (.pair (.comp (.fst .arg) src) (.snd .arg)) ageCode)
  exact openAt.both (level.both point)

def castCode (height : Code w H) (small : Poly w H)
    (src : View Bit L) (jump : View Bit T)
    (rule : Code (fun z : X × ℕ => w z.1) (fun z => test z.1 z.2))
    (arr : View Bit A) (bit : View Bit B) (i : Code w v) :
    Code w (fun x => castVote (L x) (H x) (T x) (test x) (A x) (B x) (v x)) := by
  let name := i.after (Formula.focus (h := fun z : X × ℕ => (A z.1,z.2))
    (.pair (.comp (.fst .arg) arr) (.snd .arg)) entryCode)
  let p := pollCode height small src jump rule name
  let read : Formula Bit (fun z : X × ℕ => (B z.1)[z.2]?.getD 0) :=
    .read .field (.comp (.fst .arg) bit) (.pure .index (.snd .arg)) (.lit .field 0)
  let flag := i.after (read.comp fieldOne)
  exact (flag.both p).map
    (g := fun z => if z.1 then z.2 else (0,0,0))
    (by fixed_formula) |>.cast (fun x => by simp [castVote])

end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}


def replacing {d : X × S → S} (p : Code (fun z : X × S => w z.1) d) : Edit w d :=
  ⟨p.run,p.checked.output (.split .fst .arg),p.value,p.time⟩

def electoral {f : X → ℕ → Vote} (count : Code w n)
    (voter : Code (fun z : X × ℕ => w z.1) (fun z => f z.1 z.2)) :
    Linear w n (fun x => voters (f x) (n x)) := by
  let choose := (voter.left Vote).after
    (g := fun z : ((X × ℕ) × Vote) × Vote => better z.2 z.1.2)
    (by unfold better prefer; fixed_formula)
  let seed : Code w (fun _ => (0,0,0) : X → Vote) := .fixed _ (by fixed_formula)
  exact Linear.build seed count (replacing choose)

variable {A : X → Array ℕ} {B : X → Array Bit} {R : X → Sparse} {L : X → Trail.Source}

def suppliedCode (height : Code w H) (small : Poly w H) (size : Code w n)
    (src : View Bit L) (jump : View Bit T) (data : View Bit R)
    (cutId : Code w u) (goal : Code w v) (arr : View Bit A) (bit : View Bit B) :
    Linear w (fun z => (A z).size)
      (fun z => supplied (L z) (H z) (n z) (T z) (R z) (u z) (v z) (A z) (B z)) := by
  let count := (Code.number w 2).mul (.fixed _ (.length arr))
  let target (z : X × ℕ) := rising (L z.1).2.2 (H z.1) (n z.1) (R z.1) (u z.1) (v z.1)
  let gate : Code (fun z : (X × ℕ) × ℕ => w z.1.1) (fun z => target z.1 z.2) :=
    risingCode (c := fun z : (X × ℕ) × ℕ => (L z.1.1).2.2) ((height.left ℕ).left ℕ)
      (small.change (fun z : (X × ℕ) × ℕ => z.1.1) (fun _ => le_rfl))
      ((size.left ℕ).left ℕ) (.snd (.snd (.comp (.fst (.fst .arg)) src))) (.comp (.fst (.fst .arg)) data)
      ((cutId.left ℕ).left ℕ) ((goal.left ℕ).left ℕ) (.fixed _ (by fixed_formula))
  let votes := castCode (v := Prod.snd) (test := target) (height.left ℕ) (small.change Prod.fst (fun _ => le_rfl))
    (.comp (.fst .arg) src) (.comp (.fst .arg) jump) gate (.comp (.fst .arg) arr)
    (.comp (.fst .arg) bit) (.fixed _ (by fixed_formula))
  let result := electoral (f := fun z => castVote (L z) (H z) (T z) (target (z,0)) (A z) (B z))
    count votes
  exact (result.project (g := fun p => p.2.2) (by certify_cost)).stretch (n := fun z => (A z).size)
    (.const _ 2) (fun _ => by omega)

end GMP.Panels.Thick.Navigation
