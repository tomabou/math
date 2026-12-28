import GMP.Queries.Marks.Pass

/-!
# Checkpointing the representative journals

Resetting a journal leaves the registry and the search structure
intact. Its new initial inventory is uniquely determined by the
previous inventory and the old list of changes.
-/

namespace GMP.Queries.Marks

open GMP.Cost GMP.Structures.Mutations Net
open Keys (Label)

variable {A S Y : Type} {M F N h d j : ℕ}

def clear : (d : ℕ) → {A : Type} → Network d A → Network d A
  | 0, _, s => s
  | d+1, _, s => (s.1,(s.2.1.1,#[]),clear d s.2.2)

def load : (d : ℕ) → {A : Type} → Network d A → ℕ
  | 0, _, _ => 0
  | d+1, _, s => s.2.1.2.size + load d s.2.2

theorem clear_load (d : ℕ) (s : Network d A) : load d (clear d s) = 0 := by
  induction d generalizing A with
  | zero => rfl
  | succ d ih => simp [clear,load,ih]

theorem determinate {u v w : Multiset A} {x : Command A}
    (a : Toggle x u v) (b : Toggle x u w) : v = w := by
  rcases x with ⟨f,x⟩
  cases f
  · change u = x ::ₘ v at a
    change u = x ::ₘ w at b
    have h := a.symm.trans b
    rw [Multiset.cons_inj_right] at h; exact h
  · exact a.trans b.symm

theorem replay_unique {u v w : Multiset A} {L : Multiset A → Prop} {l : List (Command A)}
    (a : Replay L u l v) (b : Replay L u l w) : v = w := by
  induction a generalizing w with
  | nil =>
    generalize eq : ([] : List (Command A)) = m at b
    cases b with
    | nil => rfl
    | snoc => simp at eq
  | @snoc v v' l x r e _ _ ih =>
    generalize eq : l ++ [x] = m at b
    cases b with
    | nil => simp at eq
    | @snoc y z k t prev step _ _ =>
      have s := congrArg List.reverse eq
      simp only [List.reverse_append,List.reverse_singleton,List.cons_append,
        List.nil_append,List.cons.injEq,List.reverse_inj] at s
      obtain ⟨rfl,rfl⟩ := s
      cases ih prev
      exact determinate e step

theorem clear_spec {t : Keys.Test (Label d A) Y} {u v : Snapshot d A}
    {s : Network d A} {x : Multiset (Head A)}
    (g : Valid M F N h d t j u s x) (a : Carries M d s u v) :
    Valid M F N h d t j v (clear d s) x := by
  induction d generalizing A j with
  | zero => exact g
  | succ d ih =>
    rw [Valid] at g
    rw [Carries] at a
    rw [Valid,clear]
    obtain ⟨xs,rfl,ord,m,k⟩ := g
    refine ⟨xs,rfl,ord,⟨m.1,?_⟩,ih k a.2⟩
    have q := replay_unique m.2 a.1.2
    rw [q]
    exact .nil _

theorem load_init {t : Keys.Test (Label d A) Y} (b : A) (z : Params) :
    load d (init d t b z).1 = 0 := by
  induction d generalizing A z with
  | zero => rfl
  | succ d ih =>
    simp only [init,birth,Cost.bind,frame,load,track,ret,newArray,Array.size_empty,Nat.zero_add]
    exact ih (t := t) (b,b) _

end GMP.Queries.Marks
