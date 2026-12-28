import GMP.Cluster.Rake.Moved
import GMP.Cluster.Rake.Leaves
import GMP.Cluster.Rake.Shrink

/-!
# An append-only hierarchy of binary merges

The scalar draft has five integer fields. The support sets and
heights below are proof data. They are not read by the algorithm.
-/

namespace GMP.Cluster.Rake

abbrev Draft := ℕ × ℕ × ℕ × ℕ × ℕ

structure Page where
  left : ℕ
  right : ℕ
  size : ℕ
  band : Band
  height : ℕ

abbrev Journal := ℕ → Page

def Page.code (r : Page) : Draft :=
  (r.left,r.right,r.size,r.band.top,r.band.low)

def Page.owns (r : Page) (j : ℕ) := r.left = j ∨ r.right = j

def labels (a : Slots) (p : Journal) : Labels := fun x => (p (a x).id).band

structure Terminal (i : ℕ) (r : Page) : Prop where
  left : r.left = 0
  right : r.right = 0
  size : r.size = 1
  singleton : r.band.region = {i}

structure Fork (i : ℕ) (p : Journal) : Prop where
  left : 0 < (p i).left ∧ (p i).left < i
  right : 0 < (p i).right ∧ (p i).right < i
  distinct : (p i).left ≠ (p i).right
  size : (p i).size = (p (p i).left).size + (p (p i).right).size
  union : (p i).band.region = (p (p i).left).band.region ∪ (p (p i).right).band.region
  belowL : (p (p i).left).height < (p i).height
  belowR : (p (p i).right).height < (p i).height

structure Catalog (N c : ℕ) (f : Shape) (p : Journal) : Prop where
  fits : N ≤ c
  leaf : ∀ i, Valid N i → Terminal i (p i)
  fork : ∀ i, N < i → i ≤ c → Fork i p
  positive : ∀ i, Valid c i → 0 < (p i).size
  boundary : ∀ i, Valid c i → Band.Exact N f (p i).band
  unique : ∀ i, Valid c i → ∀ j, Valid c j → ∀ z, 0 < z →
    (p i).owns z → (p j).owns z → i = j

def Fresh (c : ℕ) (p : Journal) (z : ℕ) :=
  ∀ i, Valid c i → ¬ (p i).owns z

def heightCap (r b i : ℕ) := if i ≤ b then r else r+1

structure Balanced (N c b r : ℕ) (f : Shape) (a : Slots) (p : Journal) : Prop where
  indexed : Indexed N c a
  catalog : Catalog N c f p
  count : c + Rake.count N a = 2*N
  bound : b ≤ c
  frame : Frame N f a (labels a p)
  fresh : ∀ x, Live a x → Fresh c p (a x).id
  roots : ∀ z, Valid c z → Fresh c p z → ∃ x, Live a x ∧ (a x).id = z
  height : ∀ i, Valid c i → (p i).height ≤ heightCap r b i

def singletonBook (f : Shape) : Journal := fun i => ⟨0,0,1,leafLabel f i,0⟩

def mergePage (p : Journal) (j k : ℕ) (mode : Bool) : Page :=
  ⟨j,k,(p j).size+(p k).size,(p j).band.join (p k).band mode,
    max (p j).height (p k).height+1⟩

def addPage (c : ℕ) (p : Journal) (z : Page) : Journal :=
  fun i => if i = c+1 then z else p i

def append (c : ℕ) (p : Journal) (a : Slots) (x y : ℕ) :=
  addPage c p (mergePage p (a x).id (a y).id (rake a x))

variable {N c b r i j k z : ℕ} {f : Shape} {a : Slots} {p : Journal}

theorem Catalog.before (h : Catalog N c f p) (hi : Valid c i) (pos : 0 < z) (ch : (p i).owns z) :
    z < i := by
  rcases le_or_gt i N with small|big
  · have t := h.leaf _ ⟨hi.1,small⟩
    exact (ch.elim (fun eq => pos.ne (t.left.symm.trans eq))
      (fun eq => pos.ne (t.right.symm.trans eq))).elim
  have s := h.fork _ big hi.2
  rcases ch with l|r
  · exact l ▸ s.left.2
  exact r ▸ s.right.2

theorem addPage_last (c : ℕ) (p : Journal) (s : Page) : addPage c p s (c+1) = s :=
  ite_eq_left rfl

theorem addPage_old (p : Journal) (s : Page) (hi : i ≤ c) : addPage c p s i = p i :=
  ite_eq_right (by omega)

theorem Fork.preserve (h : Fork i p) (hi : i ≤ c) (s : Page) : Fork i (addPage c p s) := by
  have a := addPage_old p s hi
  have l := addPage_old p s (h.left.2.le.trans hi)
  have r := addPage_old p s (h.right.2.le.trans hi)
  constructor <;> rw [a] <;> first
    | exact h.left
    | exact h.right
    | exact h.distinct
    | rw [l,r]; exact h.size
    | rw [l,r]; exact h.union
    | rw [l]; exact h.belowL
    | rw [r]; exact h.belowR

theorem initial (h : Base N f) : Balanced N N N 0 f (start N f) (singletonBook f) := by
  have cat : Catalog N N f (singletonBook f) := by
    refine ⟨le_rfl,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩,fun _ a b => (a.not_ge b).elim,
      fun _ _ => Nat.one_pos,fun _ hi => h.leafExact hi,?_⟩
    intro i _ _ _ z pos own
    exact (own.elim pos.ne pos.ne).elim
  have matchLive (i : ℕ) (hi : Valid N i) : (start N f i).id = i := by
    rw [start_at f hi]; rfl
  have eq (i) (hi : Live (start N f) i) :
      labels (start N f) (singletonBook f) i = leafLabel f i := by
    rw [labels,matchLive _ (start_live.mp hi)]; rfl
  refine ⟨h.indexed,cat,by rw [h.count]; omega,le_rfl,?_,?_,?_,fun _ _ => Nat.zero_le _⟩
  · constructor
    · intro x hx; rw [eq _ hx]; exact h.frame.exact _ hx
    · intro x hx; rw [eq _ hx]; exact h.frame.top _ hx
    · intro x hx; rw [eq _ hx]; exact h.frame.low _ hx
    · intro x y edge
      rw [eq _ edge.1,eq _ (h.arbor.below _ _ edge).2]
      exact h.frame.link x y edge
    · intro x hx y hy ne
      rw [eq _ hx,eq _ hy]
      exact h.frame.apart _ hx _ hy ne
    intro x hx nz e he touch
    rw [eq _ hx] at nz touch
    rcases h.frame.cover x hx nz e he touch with hit|⟨y,edge,hit⟩
    · exact .inl (by rw [eq _ hx]; exact hit)
    exact .inr ⟨y,edge,by rw [eq _ (h.arbor.below _ _ edge).2]; exact hit⟩
  · intro x hx i _ hit
    have pos := hx
    exact hit.elim pos.ne pos.ne
  exact fun i hi _ => ⟨i,start_live.mpr hi,matchLive _ hi⟩

end GMP.Cluster.Rake
