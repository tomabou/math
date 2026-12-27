import GeneralMatching.Priority.ReviseCode

/-! 親の代表の行のみを子の代表の集合に沿って更新する。 -/
namespace GM.Priority
open Finset WM Search Owner
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {z a i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes} {q : Tags} {t : Atlas}
  {b : Sheet} {f : Values} {o : Option Bid} {d : Bid} {τ : ℝ}
variable {c : Bool} {s : Queue ℕ} {l : List ℕ} {p' : ℕ → Mark}

def node (c : Bool) (n : ℕ) (b : Sheet) (v : ℕ) (s : Queue ℕ) (u : ℕ) :=
  if decide (u = v) then s else put n s u (if c then low n b u else none)

def reset (c : Bool) (n : ℕ) (b : Sheet) (v : ℕ) (s : Queue ℕ) (l : List ℕ) :=
  l.foldl (node c n b v) s

def wire (c : Bool) (n : ℕ) (b : Sheet) (v : ℕ) (l : List ℕ) :=
  save n b v (reset c n b v (row n b v) l)

structure Rewire (n : ℕ) (S : Nodes) (p p' : ℕ → Mark) (v : ℕ) (l : List ℕ)
    (c : Bool) : Prop where
  leaf : v ∈ S
  sub : ∀ j ∈ l, j ∈ S
  last : link p v = none ∧ link p' v = none
  previous : ∀ j ∈ l, link p j = none ∨ link p j = some v
  now : ∀ j ∈ l, j ≠ v → link p' j = if c then some v else none
  same : ∀ j < 2^n, j ∉ l → link p' j = link p j

theorem reset_ok (h : Built n s) : Built n (reset c n b v s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons u l ih =>
    apply ih
    unfold node
    split
    · exact h
    exact h.put ..

theorem reset_get (small : ∀ u ∈ l, u < 2^n) (hj : j < 2^n) :
    Trie.get n (reset c n b v s l) j =
      if j ∈ l ∧ j ≠ v then (if c then low n b j else none) else Trie.get n s j := by
  induction l generalizing s with
  | nil => simp [reset]
  | cons u l ih =>
    change Trie.get _ (reset _ _ _ _ (node c n b v s u) l) _ = _
    rw [ih (fun _ hu => small _ (List.mem_cons_of_mem _ hu))]
    simp only [List.mem_cons]
    by_cases e : j = v
    · subst j
      simp only [ne_eq,not_true_eq_false,and_false,if_false,node,decide_eq_true_eq]
      split
      · rfl
      next ne => exact put_other (small _ List.mem_cons_self) hj (Ne.symm ne)
    by_cases eq : j = u
    · subst j; simp [node,e]
    simp only [eq,false_or,node,decide_eq_true_eq]
    split
    · rfl
    split
    · rfl
    exact put_other (small _ List.mem_cons_self) hj eq

namespace Rewire
variable (h : Rewire n S p p' v l c) (sm : Peel.Short n S)
include h sm

theorem elsewhere (hj : j ∈ S) (ne : j ≠ v) :
    low n (wire c n b v l) j = low n b j := by
  rw [low,low,wire,row_other (sm _ h.leaf) (sm _ hj) ne]

theorem unchanged (hi : i ≠ v) (hj : j < 2^n) :
    expected n S p' f (wire c n b v l) i j = expected n S p f b i j := by
  have eq : link p' j = some i ↔ link p j = some i := by
    by_cases e : j = v
    · rw [e,h.last.1,h.last.2]
    by_cases a : j ∈ l
    · rw [h.now j a e]
      rcases h.previous j a with no|yes
      · simp [no,Ne.symm hi]
      · simp [yes,Ne.symm hi]
    rw [h.same j hj a]
  simp only [expected,eq]
  split
  · rfl
  split
  · rename_i ok
    exact h.elsewhere sm ok.1 (by rintro rfl; rw [h.last.1] at ok; simp at ok)
  rfl

theorem fix (s' : Sync n S p f b) (hj : j < 2^n) :
    entry n (wire c n b v l) v j = expected n S p' f (wire c n b v l) v j := by
  rw [entry,wire,row_save,reset_get (fun _ a => sm _ (h.sub _ a)) hj]
  change (if j ∈ l ∧ j ≠ v then _ else entry n b v j) = _
  rw [s'.get _ h.leaf _ hj,expected,expected]
  by_cases e : j = v
  · simp [e]
  simp only [if_neg e]
  by_cases a : j ∈ l
  · have mem := h.sub j a
    rw [if_pos ⟨a,e⟩,h.now j a e]
    have eq := h.elsewhere (b:=b) sm mem e
    unfold wire at eq
    cases c <;> simp [mem,eq]
  rw [if_neg (fun x => a x.1),h.same _ hj a]
  split
  · rename_i ok; exact (h.elsewhere sm ok.1 e).symm
  rfl

theorem holds (s' : Sync n S p f b) : Sync n S p' f (wire c n b v l) := by
  constructor
  · intro i hi
    by_cases e : i = v
    · subst i; rw [wire,row_save]; exact reset_ok (s'.built _ hi)
    rw [wire,row_other (sm _ h.leaf) (sm _ hi) e]; exact s'.built _ hi
  · intro i hi j hj
    by_cases e : i = v
    · exact e.symm ▸ h.fix sm s' hj
    rw [h.unchanged sm e hj,entry,wire,row_other (sm _ h.leaf) (sm _ hi) e]
    exact s'.get _ hi _ hj

end Rewire
end
end GM.Priority
