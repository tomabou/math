import GMP.Near.Contact.Index
import GMP.Near.Contact.Station
import GMP.Tour.Setup
import GMP.Near.Fixed.Compile
import GMP.Cords.Product

/-!
# Permanent tokens as vertices of the expanded cluster tree

All tokens located at the station map to vertex two. All other
tokens map to the vertex of their true preorder rank.
-/

namespace GMP.Near.Contact

open GMP.Near.Fixed GMP.Queries.Digit

abbrev Base := GMP.Input × Array Tree.Node

def site (z : Base × ℕ) :=
  let d := z.1.1
  let p := Tour.homeOf d d.2.size (d.1+1) z.2
  if p < d.1 then
    let r := z.1.2[p]?.getD (Tree.unseen d.1)
    2*r.1+4
  else 2

def siteCode : Formula Bit site := by fixed_formula

variable {n m e t : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {a : Array Tree.Row} {v : Array Tree.Node} {c : Cluster.Store}
    {chart : Tree.Chart G s a}

def mark (c : Cluster.Store) (chart : Tree.Chart G s a) (x : ℕ) :=
  if h : x < n then (Cluster.vertex c (chart.rank ⟨x,h⟩).val).1 else 2

theorem site_eq (index : Tree.Indexed chart v) (c : Cluster.Store) (t : ℕ) :
    site ((GMP.encode G,v),t) = mark c chart (Tour.home G t) := by
  simp only [site,Reduction.ArrayCode.encode_size]
  change (if Tour.home G t < n then
    2*(v[Tour.home G t]?.getD (Tree.unseen n)).1+4 else 2) = _
  by_cases h : Tour.home G t < n
  · rw [ite_eq_left h,mark,dite_eq_left h,index]
    rfl
  rw [ite_eq_right h,mark,dite_eq_right h]

theorem mark_valid (prepared : Cluster.Prepared n a c (Cluster.Rake.rounds n))
    (chart : Tree.Chart G s a) (x : ℕ) : Cluster.Valid (2*n+2) (mark c chart x) := by
  rw [mark]
  split
  · exact prepared.point _ (Fin.isLt _)
  · unfold Cluster.Valid
    omega

theorem mark_dummy (station : Cluster.Station n a c)
    (chart : Tree.Chart G s a) (x : ℕ) :
    Cluster.inside (Cluster.cut c (Cluster.leaf c 0).1) (mark c chart x) := by
  rw [mark]
  split
  · exact station.dummy _ (Fin.isLt _)
  · exact station.start

theorem mark_side (station : Cluster.Station n a c)
    (chart : Tree.Chart G s a) (live : (Tree.row a e).1 = true) (x : ℕ) :
    Cluster.inside (Cluster.cut c (Cluster.leaf c e).1) (mark c chart x) ↔
      Tour.Embedded.sideOf chart (Tree.row a e).2 x := by
  rw [mark,Tour.Embedded.sideOf]
  split
  · exact station.inside _ live _ (Fin.isLt _)
  · exact iff_false_intro (station.outside _ live)

end GMP.Near.Contact

/-!
# Reading one point and one path

Zero is the padding point. A path has two permanent tokens as
endpoints. Their homes may coincide or may be the extra vertex.
-/

namespace GMP.Near.Contact

open GMP.Queries.Digit GMP.Tour

def Point (n m : ℕ) (a : Array Tree.Row) (e : ℕ) :=
  e = 0 ∨ e ≤ 2*m+n ∧ (Tree.row a e).1 = true

def Way (n m : ℕ) (v : Chord) := v.1 < room n m ∧ v.2 < room n m

def token (n e : ℕ) := Cords.span (n,true,e)
def weight (p : ℕ → ℕ) (x y : Chord) :=
  Rays.crossing (Cords.values p x,Cords.values p y)

structure Context (G : Instance (Fin n) (Fin m)) (s : Finset (Fin m)) (a : Array Tree.Row)
    (u : Base) (c : Cluster.Store) (p : Points) : Prop where
  original : u.1 = GMP.encode G
  names : Tree.Named G s a u.2
  station : Cluster.Station n a c
  ready : Cluster.Prepared n a c (Cluster.Rake.rounds n)
  order : ∃ rot, Realizes G (chartOn a) rot (rankAt p)

variable {n m e t : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {a : Array Tree.Row} {v : Chord} {c : Cluster.Store} {p : Points} {u : Base}

theorem Point.allowed (h : Point n m a e) : Way n m (token n e) := by
  apply Cords.inside (α := (true,e))
  change e ≤ 2*m+n
  exact h.elim (fun eq => eq.trans_le (Nat.zero_le _)) And.left

theorem Context.vertex (h : Context G s a u c p) (t : ℕ) :
    Cluster.Valid (2*n+2) (site (u,t)) := by
  obtain ⟨chart,index⟩ := h.names
  obtain ⟨d,b⟩ := u
  have eq : d = GMP.encode G := h.original
  subst d
  rw [site_eq index c]
  exact mark_valid h.ready chart _

theorem Context.leaf (h : Context G s a u c p) (point : Point n m a e) :
    Cluster.Valid (2*n+1) (Cluster.leaf c e).1 := by
  rcases point with rfl|⟨_,live⟩
  · exact h.ready.dummy
  · exact h.ready.selected _ live

theorem cut (chart : Tree.Chart G s a) (bound : e < 2*m+n)
    (live : chartOn a e = true) :
    Cut (n+1) (2*m+n) (home G) (chartOn a) e
      (Embedded.sideOf chart (Tree.row a (e+1)).2) := by
  have embed := embedded chart
  rcases edge_cases bound with ⟨i,rfl⟩|⟨j,rfl⟩
  · have ok := (embed.ordinary i).mp live
    rw [Tree.slot_eq,chart.selected _ ok]
    exact embed.ordinary_cut _ ok
  have ok := (embed.active j).mp live
  rw [show rootSlot m j+1 = Tree.rootId m j from rfl,chart.root _ ok]
  exact embed.root_cut _ ok

end GMP.Near.Contact

namespace GMP.Near.Contact

open GMP.Queries.Digit GMP.Tour

variable {n m e t : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {a : Array Tree.Row} {v : Chord} {c : Cluster.Store} {p : Points} {u : Base}

theorem bit_flag (x : Bit) (P : Prop) [Decidable P] (h : P ↔ x ≠ 0) :
    Cluster.flag P = x := by
  by_cases m : P
  · rw [Cluster.flag,ite_eq_left m]
    exact (by decide : ∀ x : Bit, x ≠ 0 → 1 = x) _ (h.mp m)
  rw [Cluster.flag,ite_eq_right m]
  exact (not_ne_iff.mp (mt h.mpr m)).symm

theorem Context.cross (h : Context G s a u c p) (point : Point n m a e)
    (path : Way n m v) :
    Cluster.crossing c (Cluster.leaf c e).1 (site (u,v.1)) (site (u,v.2)) =
      weight (rankAt p) (token n e) v := by
  obtain ⟨chart,index⟩ := h.names
  obtain ⟨d,b⟩ := u
  have eq : d = GMP.encode G := h.original
  subst d
  apply bit_flag
  rw [(Cluster.path_spec ..).1,site_eq index c,site_eq index c]
  rcases point with rfl|⟨bound,live⟩
  · have zero : weight (rankAt p) (token n 0) v = 0 := Cords.zero_left _ _
    rw [zero]
    simp [mark_dummy h.station chart]
  cases e with
  | zero =>
    rw [chart.null] at live
    contradiction
  | succ e =>
    obtain ⟨_,showing⟩ := h.order
    have le : e < 2*m+n := bound
    rw [mark_side h.station chart live,mark_side h.station chart live]
    exact (showing.coordinate le live (cut chart le live) path.1 path.2).symm

def Disjoint (x y : Chord) := x.1 ≠ y.1 ∧ x.2 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.2

theorem Context.turn (h : Context G s a u c p) (point : Point n m a e)
    (path : Way n m v) (apart : e = 0 ∨ Disjoint (token n e) v) :
    weight (rankAt p) (token n e) v = weight (rankAt p) v (token n e) := by
  rcases apart with rfl|⟨v₁,v₂,v₃,v₄⟩
  · exact (Cords.zero_left _ _).trans (Cords.zero_right _ _).symm
  obtain ⟨_,showing⟩ := h.order
  have ok := point.allowed
  exact Cords.reverse (mt (showing.ordered.inj _ ok.1 _ path.1) v₁)
    (mt (showing.ordered.inj _ ok.2 _ path.1) v₂)
    (mt (showing.ordered.inj _ ok.1 _ path.2) v₃)
    (mt (showing.ordered.inj _ ok.2 _ path.2) v₄)

end GMP.Near.Contact
