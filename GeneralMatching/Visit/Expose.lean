import GeneralMatching.Visit.Loop

/-! 初めて外側になる葉の価格和だけを絶対時刻からの差に書き換える。 -/
namespace GM.Visit
open Finset WM Search Owner Alarm
noncomputable section

def shift (F : Tree) (s : Paint) (τ : ℝ) (g : ℕ → ℝ) (v : ℕ) :=
  g (F.top v) + stride s τ (F.top v)

def newAmount (F : Tree) (s : Paint) (τ : ℝ) (a g : ℕ → ℝ) (S : Nodes) (v : ℕ) :=
  if v ∈ S then a v + shift F s τ g v - τ else a v

structure Bridge (F : Tree) (s : Paint) (y g : ℕ → ℝ) (H : Tree) (s' : Paint)
    (y' g' : ℕ → ℝ) (τ : ℝ) (S : Nodes) : Prop extends Spread F s H s' S where
  price : ∀ v, H.height y' v = F.height y v
  carry : ∀ v ∈ H.leaves, ¬seen H s' v → shift H s' τ g' v = shift F s τ g v

variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T U : Nodes}
  {l r m : List ℕ}

theorem static (F : Tree) (s : Paint) (τ : ℝ) (a g : ℕ → ℝ) (S : Nodes) :
    Alarm.steady S a (newAmount F s τ a g S) :=
  fun _ nv => if_neg nv

theorem Bridge.expose (p : Bridge F s y g H s' y' g' τ S) (eq : Offset F s y τ a g) :
    Offset H s' y' τ (newAmount F s τ a g S) g' := by
  intro v hv
  have hv' : v ∈ F.leaves := p.leaves ▸ hv
  rw [p.price v,eq v hv']
  by_cases o : seen H s' v
  · rw [if_pos o,Outer.up o,add_zero]
    by_cases a0 : seen F s v
    · rw [newAmount,if_neg (p.fixed hv' a0),if_pos a0,Outer.up a0,add_zero]
    have h : v ∈ S := p.new.symm ▸ mem_sdiff.mpr
      ⟨mem_lit.mpr ⟨hv,o⟩,fun a => a0 (mem_lit.mp a).2⟩
    rw [newAmount,if_pos h,if_neg a0,shift]; ring
  rw [if_neg o,if_neg (mt (p.before hv') o),newAmount,if_neg (p.hidden o),add_assoc,add_assoc]
  exact congrArg _ (p.carry v hv o).symm

abbrev From := (ℕ × ℝ) × Atlas × Cards × Reals

def adjust (u : From) (v : ℕ) : ℝ :=
  let i := owner u.1.1 u.2.1 v
  Trie.price u.1.1 u.2.2.2 v + offset u.1.2 (Alarm.read u.1.1 u.2.2.1 i) - u.1.2
def update (u : From) (A : Reals) (v : ℕ) := Trie.put u.1.1 A (v,adjust u v)
def expose (u : From) (l : List ℕ) := l.foldl (update u) u.2.2.2

variable {h : Cards} {t : Atlas} {q : Tags} {rep : ℕ → ℕ} {A : Reals}

theorem read_adjust (p : Alarm.Prepared n F s y τ g rep t q h)
    (ha : ∀ v ∈ F.leaves, Trie.price n A v = a v) (hv : v ∈ F.leaves) :
    adjust ((n,τ),t,h,A) v = a v + shift F s τ g v - τ := by
  simp only [adjust,p.stamp.owner p.sm hv,ha v hv,p.card.shift (Tree.index (F.leaves_sub hv)),shift]

theorem update_price (init : From) (l : List ℕ) (A : Reals) (hi : i < 2^init.1.1)
    (sm : ∀ v ∈ l, v < 2^init.1.1) :
    Trie.price init.1.1 (l.foldl (update init) A) i =
      if i ∈ l then adjust init i else Trie.price init.1.1 A i := by
  induction l generalizing A with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons,ih _ (fun _ he => sm _ (List.mem_cons_of_mem _ he))]
    by_cases e : i = v
    · subst i; simp [update,Trie.price,Trie.put,Trie.lookup,Trie.get_set_self]
    simp [e,update,Trie.price,Trie.put,Trie.lookup,Trie.get_set_ne _ _ _ (sm _ List.mem_cons_self) hi e]

theorem expose_ok (p : Alarm.Prepared n F s y τ g rep t q h)
    (ha : ∀ v ∈ F.leaves, Trie.price n A v = a v)
    (cat : Catalog S id l) (sub : S ⊆ F.leaves) (hv : v ∈ F.leaves) :
    Trie.price n (expose ((n,τ),t,h,A) l) v = newAmount F s τ a g S v := by
  have sm (i) (hi : i ∈ l) : i < 2^n :=
    p.sm _ (F.leaves_sub (sub (cat.indices.2 ▸ List.mem_toFinset.mpr hi)))
  have equiv : v ∈ l ↔ v ∈ S := by rw [←List.mem_toFinset,cat.indices.2]
  have h0 := update_price ((n,τ),t,h,A) l A (p.sm v (F.leaves_sub hv)) sm
  simp only [expose,newAmount,read_adjust p ha hv,equiv,ha v hv] at *
  exact h0

end
end GM.Visit

