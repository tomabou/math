import GeneralMatching.Alarm.RunCode
import WeightedMatching.Trie.Group

/-! 入力を両端点の番号でそれぞれ分類する。各葉の辺列の長さを両端ごとに合計する。 -/
namespace GM.Visit
open Finset WM Search Owner Alarm
noncomputable section

abbrev Buckets := Trie.Bags GM.Edge
abbrev Neighbours := Buckets × Buckets

def lhs (w : GM.Edge) := w.2.1
def rhs (w : GM.Edge) := w.2.2.1
def divide (n : ℕ) (l : GM.Edges) : Neighbours :=
  (Trie.group n lhs l,Trie.group n rhs l)

def arcs (n : ℕ) (a : Neighbours) (i : ℕ) :=
  (Trie.bucket n a.1 i ++ Trie.bucket n a.2 i).map Prod.fst

def gather (n : ℕ) (a : Neighbours) (l : List ℕ) := l.flatMap (arcs n a)

def sizeOfSide (G : Network) (f : ℕ → ℕ) (i : ℕ) :=
  (G.E.filter fun e => f e = i).card
def degree (G : Network) (i : ℕ) := sizeOfSide G G.a i + sizeOfSide G G.b i
def amount (G : Network) (S : Nodes) := ∑ i ∈ S, degree G i

structure Adjacent (n : ℕ) (G : Network) (b : Neighbours) : Prop where
  size : ∀ i ∈ G.V, (arcs n b i).length = degree G i
  mem : ∀ i ∈ G.V, ∀ e, e ∈ arcs n b i ↔ e ∈ G.E ∧ G.atVertex e i

variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T U : Nodes}
  {l r m : List ℕ}

variable {b : Neighbours} {data : GM.Edges}

theorem sum_size {f : ℕ → ℕ} (valid : ∀ e ∈ G.E, f e ∈ G.V) :
    ∑ i ∈ G.V, sizeOfSide G f i = G.E.card := by
  have h : Parts G.E G.V (fun i => G.E.filter fun e => f e = i) := by
    apply Parts.members
    · exact fun _ _ => filter_subset .. 
    · exact fun _ he => ⟨_,valid _ he,mem_filter.mpr ⟨he,rfl⟩⟩
    exact fun _ _ _ _ _ a b => (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2
  exact h.card.symm

theorem total (G : Network) : amount G G.V = 2*G.E.card := by
  unfold amount degree
  rw [sum_add_distrib,sum_size (f:=G.a) (fun e he => (G.bounds _ he).1),
    sum_size (f:=G.b) (fun e he => (G.bounds _ he).2),two_mul]

theorem group_side (cat : Catalog G.E (edgeValue G) data) (sm : Peel.Short n G.V)
    (key : GM.Edge → ℕ) (f : ℕ → ℕ) (fit : ∀ e ∈ G.E, f e ∈ G.V)
    (eq : ∀ e, key (edgeValue G e) = f e) (hi : i ∈ G.V) :
    Catalog (G.E.filter fun e => f e = i) (edgeValue G) (Trie.bucket n (Trie.group n key data) i) := by
  have small : Trie.Bounded n key data := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := cat.mem.mp hx
    rw [eq]; exact sm _ (fit _ he)
  rw [Trie.bucket_group small (sm _ hi),Trie.segment]
  apply cat.mask (filter_subset ..)
  intro e he; simp [he,eq]

theorem divide_ok (cat : Catalog G.E (edgeValue G) data) (sm : Peel.Short n G.V) :
    Adjacent n G (divide n data) := by
  have p := fun i hi => group_side cat sm lhs G.a (fun _ he => (G.bounds _ he).1)
    (fun _ => rfl) (i:=i) hi
  have q := fun i hi => group_side cat sm rhs G.b (fun _ he => (G.bounds _ he).2)
    (fun _ => rfl) (i:=i) hi
  constructor
  · intro i hi
    simp only [arcs,List.length_map,List.length_append,divide,(p i hi).length,(q i hi).length]
    rfl
  · intro i hi e
    rw [arcs,List.map_append,List.mem_append]
    simp only [divide,((p i hi).map Prod.fst).mem,((q i hi).map Prod.fst).mem,mem_filter,
      edgeValue,Ends.atVertex]
    simp [and_or_left]

theorem Adjacent.gather_ok (h : Adjacent n G b) (cat : Catalog S id l) (sub : S ⊆ G.V) :
    Touches G S (gather n b l) := by
  constructor
  · intro e he
    obtain ⟨i,hi,p⟩ := List.mem_flatMap.mp he
    exact ((h.mem i (sub (cat.indices.2 ▸ List.mem_toFinset.mpr hi)) e).mp p).1
  · intro e he no
    have misses (i) (w : G.atVertex e i) : i ∉ S := fun hi =>
      no (List.mem_flatMap.mpr ⟨i,cat.get hi,(h.mem _ (sub hi) _).mpr ⟨he,w⟩⟩)
    exact ⟨misses _ (.inl rfl),misses _ (.inr rfl)⟩

theorem Adjacent.gather_len (h : Adjacent n G b) (cat : Catalog S id l) (sub : S ⊆ G.V) :
    (gather n b l).length = amount G S := by
  rw [gather,List.length_flatMap,cat.sum]
  exact sum_congr rfl (fun _ hi => h.size _ (sub hi))

end
end GM.Visit

