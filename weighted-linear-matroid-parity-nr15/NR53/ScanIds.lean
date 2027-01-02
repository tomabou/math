import NR53.Argmax
import NR53.Budget

/-! Unpacked index arrays. Enumerate a set presented by a decidable
single-index test using only one counter, one scan and single writes. -/
set_option autoImplicit false
namespace NR53
open Finset
abbrev Ids := ℕ × Mem ℕ

def pushId (i : ℕ) (a : Ids) : Ids :=
  (a.1+1,store a.2 a.1 i)

def enumerate (f : ℕ → Bool) : ℕ → Ids :=
  scan (0,fun _ => 0) (fun i a => if f i then pushId i a else a)

structure Lists (f : ℕ → Bool) (n : ℕ) (a : Ids) : Prop where
  valid : ∀ i < a.1, a.2 i < n ∧ f (a.2 i)
  all : ∀ j < n, f j → ∃ i < a.1, a.2 i = j
  inject : ∀ i < a.1, ∀ j < a.1, a.2 i = a.2 j → i = j

variable {n : ℕ} {a : Ids} {f : ℕ → Bool}
theorem Lists.push (u : Lists f n a) (t : f n) : Lists f (n+1) (pushId n a) := by
  constructor
  · intro i hi
    change i < a.1+1 at hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · simp [e,pushId,t]
    · simp only [pushId,store_other _ _ e.ne]
      exact ⟨Nat.lt_succ_of_lt (u.valid i e).1,(u.valid i e).2⟩
  · intro j hj v
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|e
    · exact ⟨a.1,Nat.lt_succ_self _,(store_same _ _ _).trans e.symm⟩
    obtain ⟨i,h,t⟩ := u.all _ e v
    exact ⟨i,Nat.lt_succ_of_lt h,(store_other _ _ h.ne).trans t⟩
  · intro i hi j hj e
    simp only [pushId,store] at hi hj e
    split_ifs at e
    · omega
    · have := (u.valid j (by omega)).1; omega
    · have := (u.valid i (by omega)).1; omega
    · exact u.inject i (by omega) j (by omega) e

theorem enumerate_spec (f : ℕ → Bool) (n : ℕ) : Lists f n (enumerate f n) := by
  induction n with
  | zero => constructor <;> simp [enumerate,scan]
  | succ n ih =>
    change Lists f (n+1) (if f n then pushId n (enumerate f n) else enumerate f n)
    split
    · exact ih.push (by assumption)
    · rename_i skip
      refine ⟨fun i hi => ⟨Nat.lt_succ_of_lt (ih.valid _ hi).1,(ih.valid _ hi).2⟩,?_,ih.inject⟩
      intro j hj v
      exact ih.all _ (by have : j ≠ n := fun eq => skip (eq ▸ v); omega) v

variable {I : Type*} {X F : Type} [Field F] [DecidableEq F] {T : I → ℝ}

theorem Fixed.enumerate {n : X → ℕ} {ok : X × ℕ → Bool}
    (hn : Fixed F n) (ht : Fixed F ok) (a : I → X)
    (h : Budget T) (b : ∀ i, (n (a i) : ℝ) ≤ T i) :
    Paid F a (fun i => NR53.enumerate (fun j => ok (a i,j)) (n (a i))) T := by
  have w := Fixed.var (F := F) (X := (X × ℕ) × Ids)
  have body := (w.fst.seq ht).branch
    ((w.snd.fst.inc (.num 1)).pair (w.snd.snd.put w.snd.fst w.fst.snd)) w.snd
  exact hn.payScan ((Fixed.num 0).pair (Fixed.num 0).empty) body a h b

end NR53
