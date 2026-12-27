import GeneralMatching.Priority.Rows

/-! 一件の変更後、次に変わりうるのは直上の一件だけである。 -/
namespace GM.Priority
open Finset WM Search Owner
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {z a i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes} {q : Tags} {t : Atlas}
  {b : Sheet} {f : Values} {o : Option Bid} {d : Bid} {τ : ℝ}

def save (n : ℕ) (b : Sheet) (v : ℕ) (s : Queue ℕ) :=
  Trie.put n b (v,s)

def write (n : ℕ) (b : Sheet) (v u : ℕ) (o : Option Bid) :=
  save n b v (put n (row n b v) u o)

@[simp] theorem row_save (n : ℕ) (b : Sheet) (v : ℕ) (s : Queue ℕ) :
    row n (save n b v s) v = s := by
  simp [row,save,Trie.lookup,Trie.put,Trie.get_set_self]

theorem row_other {s : Queue ℕ} (hv : v < 2^n) (hi : i < 2^n) (ne : i ≠ v) :
    row n (save n b v s) i = row n b i := by
  rw [row,save,Trie.lookup,Trie.put,Trie.get_set_ne _ _ _ hv hi ne]; rfl

structure Patch (n : ℕ) (S : Nodes) (p : ℕ → Mark) (f : Values) (b : Sheet)
    (v u : ℕ) (o : Option Bid) : Prop where
  leaf : v ∈ S
  key : u < 2^n
  built : ∀ i ∈ S, Built n (row n b i)
  set : o = expected n S p f b v u
  rest : ∀ i ∈ S, ∀ j < 2^n, (i = v → j ≠ u) → entry n b i j = expected n S p f b i j

def assign (f : Values) (v : ℕ) (o : Option Bid) : Values := fun i => if i = v then o else f i

theorem Sync.change (h : Sync n S p f b) (hv : v ∈ S) (len : v < 2^n) (o : Option Bid) :
    Patch n S p (assign f v o) b v v o := by
  refine ⟨hv,len,h.built,by simp [expected,assign],?_⟩
  intro i hi j hj ne
  rw [h.get _ hi _ hj,expected,expected]
  split
  · subst j
    rw [assign,if_neg (fun e => ne e e)]
  rfl

namespace Patch
variable (h : Patch n S p f b v u o)
include h

theorem built' (sm : Peel.Short n S) (i) (hi : i ∈ S) :
    Built n (row n (write n b v u o) i) := by
  unfold write
  by_cases e : i = v
  · subst i; rw [row_save]; exact (h.built _ hi).put _ _
  rw [row_other (sm _ h.leaf) (sm _ hi) e]; exact h.built _ hi

theorem corrected (sm : Peel.Short n S) (hi : i ∈ S) (hj : j < 2^n) :
    entry n (write n b v u o) i j = expected n S p f b i j := by
  unfold entry write
  by_cases e : i = v
  · subst i
    rw [row_save]
    by_cases d : j = u
    · subst j; rw [put_self]; exact h.set
    rw [put_other h.key hj d]; exact h.rest _ hi _ hj fun _ => d
  rw [row_other (sm _ h.leaf) (sm _ hi) e]
  exact h.rest _ hi _ hj fun eq => False.elim (e eq)

theorem other (sm : Peel.Short n S) (hi : i ∈ S) (hj : j < 2^n)
    (ok : j = v → link p v ≠ some i) :
    entry n (write n b v u o) i j = expected n S p f (write n b v u o) i j := by
  rw [h.corrected sm hi hj,expected,expected]
  split
  · rfl
  split
  · rename_i h'
    have ne : j ≠ v := by rintro rfl; exact ok rfl h'.2
    rw [low,low,write,row_other (sm _ h.leaf) hj ne]
  rfl

theorem done (sm : Peel.Short n S) (e : link p v = none) :
    Sync n S p f (write n b v u o) :=
  ⟨h.built' sm,fun _ hi _ hj => h.other sm hi hj (by simp [e])⟩

theorem next (sm : Peel.Short n S) (e : link p v = some w) (hw : w ∈ S) (ne : v ≠ w) :
    Patch n S p f (write n b v u o) w v (low n (write n b v u o) v) := by
  refine ⟨hw,sm _ h.leaf,h.built' sm,by simp [expected,ne,h.leaf,e],?_⟩
  intro i hi j hj safe
  apply h.other sm hi hj
  intro eq val
  exact safe (Option.some.inj (val.symm.trans e)) eq

end Patch
end
end GM.Priority
