import GeneralMatching.Alarm.Time

/-!
根の予約表と、外側同士の原辺の予約表。後者の中には縮約によって
両端が同じ根になったものも残してよい。各予約は辺番号か展開する根の番号を持つ。
-/
namespace GM.Alarm
open Finset WM Search Owner GM.Priority
noncomputable section

abbrev Action := ℕ ⊕ ℕ
abbrev Notice := Offer Action
abbrev Diary := Queue Action

def duel (G : Network) (a : ℕ → ℝ) (e : ℕ) : Notice := (gap G a e/2,.inr e)
def visit (g : ℕ → ℝ) (i : ℕ) (c : Bid) : Notice := (c.1 - g i,.inr c.2)
def expire (y : ℕ → ℝ) (τ : ℝ) (i : ℕ) : Notice := (τ + y i,.inl i)

inductive Request (F : Tree) (s : Paint) (y : ℕ → ℝ) (τ : ℝ) (g : ℕ → ℝ)
    (f : Priority.Values) (i : ℕ) : Notice → Prop
| openAt : i ∈ F.R → i ∈ F.branch → Inner s i → Request F s y τ g f i (expire y τ i)
| reach {u c} : i ∈ F.R → Far s i → u ∈ F.leaves → F.top u = i → f u = some c →
    Request F s y τ g f i (visit g i c)

def Exact (n : ℕ) (F : Tree) (s : Paint) (y : ℕ → ℝ) (τ : ℝ) (g : ℕ → ℝ)
    (f : Priority.Values) (m : Diary) (i : ℕ) :=
  Least (Request F s y τ g f i) (Trie.get n m i)

structure Booked (n : ℕ) (F : Tree) (s : Paint) (y : ℕ → ℝ) (τ : ℝ) (g : ℕ → ℝ)
    (f : Priority.Values) (m : Diary) : Prop where
  built : Built n m
  root : ∀ i < 2^n, Exact n F s y τ g f m i

structure Present (n : ℕ) (F : Tree) (G : Network) (s : Paint) (a : ℕ → ℝ)
    (f : Priority.Values) (q : Diary) : Prop where
  built : Built n q
  pair : ∀ e < 2^n, ∀ x, Trie.get n q e = some x →
    e ∈ G.E ∧ seen F s (G.a e) ∧ seen F s (G.b e) ∧ x = duel G a e
  leaf : ∀ u ∈ F.leaves, ¬ seen F s u → ∀ c, f u = some c →
    ∃ v e, e ∈ G.E ∧ G.joins v e u ∧ seen F s v ∧ c = (gap G a e,e)

structure Charged (n : ℕ) (F : Tree) (G : Network) (s : Paint) (a : ℕ → ℝ)
    (f : Priority.Values) (q : Diary) (e : ℕ) : Prop where
  pair : seen F s (G.a e) → seen F s (G.b e) → External F G.toEnds e →
    Trie.get n q e = some (duel G a e)
  leaf : ∀ v u, G.joins v e u → seen F s v → ¬ seen F s u → AtMost (f u) (gap G a e)

def Covered (n : ℕ) (F : Tree) (G : Network) (s : Paint) (a : ℕ → ℝ)
    (f : Priority.Values) (q : Diary) :=
  ∀ e ∈ G.E, Charged n F G s a f q e

def soon (q m : Diary) := best (Trie.summary q) (Trie.summary m)

variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}
variable {f f' : Priority.Values} {q m q' m' : Diary} {x : Notice} {b : Sheet} {t : Atlas}
  {r : ℕ → ℕ} {o : Option Notice} {l : List ℕ} {c : Bid}

theorem Request.root (h : Request F s y τ g f i x) : i ∈ F.R := by
  cases h <;> assumption

theorem Booked.advance (h : Booked n F s y τ g f m) (δ : ℝ) :
    Booked n F s (Search.advance F s y δ) (τ+δ) g f m := by
  refine ⟨h.built,fun i hi => ?_⟩
  have eq (hr : i ∈ F.R) (c : Inner s i) :
      expire (Search.advance F s y δ) (τ+δ) i = expire y τ i := by
    rw [expire,expire,advance_root hr,c.down]; congr 1; ring
  constructor
  · intro x hx
    cases (h.root i hi).mem hx with
    | openAt hr hb c => rw [←eq hr c]; exact .openAt hr hb c
    | reach hr hfar hu e val => exact .reach hr hfar hu e val
  · intro x hx
    cases hx with
    | openAt hr hb c => rw [eq hr c]; exact (h.root i hi).min (.openAt hr hb c)
    | reach hr hfar hu e val => exact (h.root i hi).min (.reach hr hfar hu e val)

theorem Booked.soon (h : Booked n F s y τ g f m) (hi : i < 2^n)
    (hr : Request F s y τ g f i x) :
    AtMost (Alarm.soon q m) x.1 := best_right (h.built.pass ((h.root i hi).min hr))

end
end GM.Alarm

