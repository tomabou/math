import NR53.CleanCode

/-! Nodes of a laminar family on an array of cut indicators.
Number the live edges by the array scan, with the last site the root. -/
set_option autoImplicit false
namespace NR53.Forest
section
open Matrix Finset Phase
variable (m : ℕ) (t : TreeData)

def edges := enumerate (fun i => decide (0 < t.2.2.2 i)) t.1
def count := (edges t).1
def inv := Refine.last (edges t).2 (count t)
def inside (k i : ℕ) :=
  if k < count t then t.2.2.1 ((edges t).2 k) i else true

def root : Fin (count t+1) := Fin.last (count t)
def area (k : Fin (count t+1)) : Selection m := univ.filter (fun i => inside t k i)
def child (i : Fin t.1) : Fin (count t+1) :=
  if hi : inv t i.val < count t then ⟨inv t i.val,by omega⟩ else root t

theorem listing : Lists (fun i => decide (0 < t.2.2.2 i)) t.1 (edges t) := enumerate_spec _ _

theorem live_count : (readTree m t).live.card = count t := by
  obtain ⟨g,l,_⟩ := (listing t).labels (P := (readTree m t).live)
    (fun i => by simp [readTree])
  exact l.card

theorem edge (i : Fin t.1) (hi : i ∈ (readTree m t).live) :
    inv t i.val < count t ∧ (edges t).2 (inv t i.val) = i.val := by
  have p : decide (0 < t.2.2.2 i.val) = true := decide_eq_true (Prices.mem_live.mp hi)
  obtain ⟨k,hk,eq⟩ := (listing t).all _ i.isLt p
  have a := Refine.last_mem (edges t).2 hk
  rw [eq] at a
  exact a

theorem actual (i : Fin t.1) (hi : i ∈ (readTree m t).live) :
    (child t i).val = inv t i.val := by
  rw [child,dite_eq_left (edge m t _ hi).1]

theorem label {k : Fin (count t+1)} (ne : k ≠ root t) :
    ∃ i ∈ (readTree m t).live, child t i = k := by
  have lt : k.val < count t := by
    have h : k.val ≠ count t := fun e => ne (Fin.ext e)
    omega
  obtain ⟨h,z⟩ := (listing t).valid _ lt
  let i : Fin t.1 := ⟨(edges t).2 k.val,h⟩
  have hi : i ∈ (readTree m t).live := Prices.mem_live.mpr (of_decide_eq_true z)
  obtain ⟨u,l⟩ := edge m t i hi
  exact ⟨i,hi,Fin.ext ((actual _ _ _ hi).trans ((listing t).inject _ u _ lt l))⟩

theorem top : area m t (root t) = univ := by
  ext; simp [area,inside,root]

theorem below (i : Fin t.1) (hi : i ∈ (readTree m t).live) :
    area m t (child t i) = (readTree m t).side i := by
  ext x
  obtain ⟨l,z⟩ := edge m t i hi
  simp [area,inside,actual m t i hi,l,z,readTree]

theorem regions (S : Selection m) (nest : (readTree m t).Nested) (odd : (readTree m t).oddSides S)
    (simp : (readTree m t).Simple S) (ev : S.card%2 = 0) (pos : 0 < m) :
    ∃ R : Regions (readTree m t) (count t+1),
      R.area = area m t ∧ R.child = child t ∧ R.root = root t := by
  have alt (k : Fin (count t+1)) : k = root t ∨
      ∃ i ∈ (readTree m t).live, child t i = k := by
    by_cases h : k = root t
    · exact Or.inl h
    · exact Or.inr (label _ _ h)
  have prop (i) (hi : i ∈ (readTree m t).live) :=
    Prices.region_proper odd ev hi
  refine ⟨⟨root t,area m t,child t,top _ _,below _ _,?_,fun _ h => label _ _ h,
    ?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · intro i hi eq
    exact prop i hi (by rw [← below m t _ hi,eq,top])
  · intro k l eq
    rcases alt k with rfl|⟨i,hi,rfl⟩ <;> rcases alt l with rfl|⟨j,hj,rfl⟩
    · rfl
    · exact (prop _ hj (by rw [← below m t _ hj,← eq,top])).elim
    · exact (prop _ hi (by rw [← below m t _ hi,eq,top])).elim
    · rw [below m t _ hi,below m t _ hj] at eq
      exact congrArg _ (simp.distinct hi hj eq)
  · intro i hi j hj eq
    have h := congrArg Fin.val eq
    rw [actual m t i hi,actual m t j hj] at h
    exact Fin.ext ((edge m t _ hi).2.symm.trans
      ((congrArg (edges t).2 h).trans (edge m t _ hj).2))
  · intro k
    rcases alt k with rfl|⟨i,hi,rfl⟩
    · rw [top]; exact ⟨⟨0,pos⟩,mem_univ _⟩
    · rw [below m t _ hi]; exact Prices.region_nonempty odd hi
  · intro k l
    rcases alt k with rfl|⟨i,hi,rfl⟩
    · exact Or.inr (Or.inl (by rw [top]; exact subset_univ _))
    rcases alt l with rfl|⟨j,hj,rfl⟩
    · exact Or.inl (by rw [top]; exact subset_univ _)
    rw [below m t _ hi,below m t _ hj]
    exact nest i j

/-! A nonempty region k is a strict subregion of l precisely when
l is larger and contains one fixed member of k. This allows all
parent queries using two scalar table lookups per comparison. -/
section

def sizes := tab 0 (count t+1) (fun k =>
  totalN m (fun i => if inside t k i then 1 else 0))
def sample := tab 0 (count t+1) (fun k => largest (inside t k) (fun _ => 0) m)
def ancestor (k l : ℕ) :=
  decide (sizes m t k < sizes m t l) && inside t l (sample m t k)

def best (n : ℕ) (sizes : Mem ℕ) (keep : ℕ → Bool) :=
  largest keep (fun k => 0-(sizes k:ℤ)) n

def owner := tab 0 m (fun i => best (count t+1) (sizes m t) (fun k => inside t k i))
def parent := tab 0 (count t+1) (fun k => best (count t+1) (sizes m t) (ancestor m t k))
def above := tab 0 (count t+1) (fun k =>
  totalN (count t+1) (fun l => if ancestor m t k l then 1 else 0))

theorem best_bounded (n) (a : Mem ℕ) (q : ℕ → Bool) (pos : 0 < n) :
    best n a q < n := by
  have := largest_bound q (fun k => 0-(a k:ℤ)) n
  unfold best; omega

theorem best_spec {n i} (a : Mem ℕ) {q : ℕ → Bool} (hi : i < n) (h : q i) :
    q (best n a q) ∧ a (best n a q) ≤ a i := by
  obtain ⟨v,l⟩ := largest_spec q (fun k => 0-(a k:ℤ)) n i hi h
  exact ⟨v,by unfold best; omega⟩

theorem inside_iff (k : Fin (count t+1)) (x : Fin m) :
    inside t k.val x.val ↔ x ∈ area m t k := by simp [area]

theorem sizes_eq (k : Fin (count t+1)) : sizes m t k.val = (area m t k).card := by
  rw [sizes,tab_in _ _ k.isLt,area,card_filter]
  rfl

theorem sampled (k : Fin (count t+1)) (ne : (area m t k).Nonempty) :
    ∃ x ∈ area m t k, x.val = sample m t k.val := by
  obtain ⟨y,hy⟩ := ne
  have a := largest_spec (inside t k.val) (fun _ => 0) m _ y.isLt ((inside_iff m t _ _).mpr hy)
  have s := largest_bound (inside t k.val) (fun _ => 0) m
  have hy' := y.isLt
  have b : largest (inside t k.val) (fun _ => 0) m < m := by omega
  rw [sample,tab_in _ _ k.isLt]
  exact ⟨⟨_,b⟩,(inside_iff _ _ _ _).mp a.1,rfl⟩

variable {m t} (R : Regions (readTree m t) (count t+1)) (eq : R.area = area m t)
include eq

theorem ancestor_iff (k l : Fin (count t+1)) :
    ancestor m t k.val l.val ↔ R.area k ⊂ R.area l := by
  obtain ⟨x,hx,h⟩ := sampled m t k (by rw [← eq]; exact R.nonempty _)
  rw [ancestor,Bool.and_eq_true,decide_eq_true_eq,sizes_eq,sizes_eq,← h,inside_iff,← eq]
  rw [← eq] at hx
  refine ⟨fun a => Finset.ssubset_iff_subset_ne.mpr
    ⟨R.meet hx a.2 a.1.le,fun z => (ne_of_lt a.1) (congrArg card z)⟩,
    fun t => ⟨card_lt_card t,t.1 hx⟩⟩

theorem owner_spec (x : Fin m) :
    ∃ k : Fin (count t+1), k.val = owner m t x.val ∧ x ∈ R.area k ∧
      ∀ l, x ∈ R.area l → R.area k ⊆ R.area l := by
  let b := fun k => inside t k x.val
  let k : Fin (count t+1) := ⟨best _ (sizes m t) b,best_bounded _ _ _ (by omega)⟩
  have fact (l : Fin (count t+1)) (hl : x ∈ R.area l) :
      x ∈ R.area k ∧ (R.area k).card ≤ (R.area l).card := by
    rw [eq] at hl ⊢
    rw [← sizes_eq,← sizes_eq,← inside_iff]
    exact best_spec _ (q := b) l.isLt ((inside_iff _ _ _ _).mpr hl)
  have t := (fact R.root (by rw [R.top]; exact mem_univ _)).1
  refine ⟨k,?_,t,fun l h => R.meet t h (fact l h).2⟩
  rw [owner,tab_in _ _ x.isLt]

theorem parent_spec (k : Fin (count t+1)) :
    ∃ l : Fin (count t+1), l.val = parent m t k.val ∧
      (k ≠ R.root → R.area k ⊂ R.area l ∧ ∀ j, R.area k ⊂ R.area j → R.area l ⊆ R.area j) := by
  let l : Fin (count t+1) := ⟨best _ (sizes m t) (ancestor m t k.val),best_bounded _ _ _ (by omega)⟩
  refine ⟨l,by rw [parent,tab_in _ _ k.isLt],?_⟩
  intro ne
  have fact (j) (hj : R.area k ⊂ R.area j) :
      R.area k ⊂ R.area l ∧ (R.area l).card ≤ (R.area j).card := by
    rw [← ancestor_iff R eq,eq,← sizes_eq,← sizes_eq]
    exact best_spec _ j.isLt ((ancestor_iff R eq _ _).mpr hj)
  obtain ⟨j,a,_⟩ := R.parent _ ne
  have t := (fact j a).1
  obtain ⟨x,hx⟩ := R.nonempty k
  exact ⟨t,fun i hi => R.meet (t.1 hx) (hi.1 hx) (fact _ hi).2⟩

end

end

/-! Scalar representations of the locations, incidence and coloring. -/
section
open Finset Phase
variable (m : ℕ) (t : TreeData)

abbrev Graph := ℕ × Mem ℕ × Mem (Mem Bool) × Mem Bool

def incident := grid false (count t+1) t.1 (fun k i =>
  decide (0 < t.2.2.2 i) &&
    (decide (inv t i = k) || decide (parent m t (inv t i) = k)))

def paint := tab false (count t+1) (fun k => decide (above m t k % 2 = 1))
def graph : Graph := (count t+1,owner m t,incident m t,paint m t)

structure ForSet (S : Selection m) (G : Locations m t.1 (count t+1)) : Prop where
  fits : G.Fits (readTree m t)
  paths : G.Paths (readTree m t)
  reduced : (G.nodes S).Reduced S.card
  seat : ∀ x, (G.site x).val = owner m t x.val
  branch : ∀ k i, incident m t k.val i.val ↔ i ∈ G.star k
  tint : ∀ k, paint m t k.val = G.color k

theorem layout (S : Selection m) (nest : (readTree m t).Nested) (odd : (readTree m t).oddSides S)
    (simp : (readTree m t).Simple S) (ev : S.card%2 = 0) (pos : 0 < S.card) :
    ∃ G, ForSet m t S G := by
  obtain ⟨R,a,b,_⟩ := regions m t S nest odd simp ev (lt_of_lt_of_le pos (by simpa using card_le_univ S))
  choose o ho home least using owner_spec R a
  choose u hu p using parent_spec R a
  let H : Hierarchy (readTree m t) (count t+1) :=
    ⟨R,o,u,home,fun x k => least x k,fun k h => (p k h).1,fun k h => (p k h).2⟩
  have c := H.reduced odd simp ev pos
    (by rw [live_count])
  refine ⟨H.loc,H.fits,H.paths,c,ho,?_,?_⟩
  · intro k i
    rw [incident,grid,tab_in _ _ k.isLt,tab_in _ _ i.isLt,Bool.and_eq_true,
      decide_eq_true_eq,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    change 0 < (readTree m t).len i ∧ _ ↔ i ∈ H.base k ∪ H.kids k
    rw [mem_union,Hierarchy.base,Hierarchy.kids,mem_filter,mem_filter,← and_or_left,
      ← Prices.mem_live]
    exact and_congr_right (fun hi => by
      have y : H.child i = child t i := congrFun b i
      change _ ↔ H.child i = k ∨ u (H.child i) = k
      rw [y,← actual m t _ hi,← hu,Fin.val_inj,Fin.val_inj])
  · intro k
    change _ = H.shade k
    rw [paint,tab_in _ _ k.isLt,above,tab_in _ _ k.isLt,
      Hierarchy.shade,Hierarchy.supers,card_filter,totalN]
    simp only [ancestor_iff R a,H]

structure Describes (G : Locations m t.1 (count t+1)) : Prop where
  fits : G.Fits (readTree m t)
  paths : G.Paths (readTree m t)
  reduced : (G.nodes univ).Reduced m
  seat : ∀ x, (G.site x).val = owner m t x.val
  branch : ∀ k i, incident m t k.val i.val ↔ i ∈ G.star k
  tint : ∀ k, paint m t k.val = G.color k

theorem graph_spec (nest : (readTree m t).Nested) (odd : (readTree m t).oddSides univ)
    (simp : (readTree m t).Simple univ) (ev : m%2 = 0) (pos : 0 < m) :
    ∃ G, Describes m t G := by
  obtain ⟨G,d⟩ := layout m t univ nest odd simp (by simpa using ev) (by simpa using pos)
  exact ⟨G,d.fits,d.paths,by simpa using d.reduced,d.seat,d.branch,d.tint⟩

end

end NR53.Forest
