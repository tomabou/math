import NR15.Run.Deliver

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


/-- Finite transcripts. An absent input means a local step. Every
transition produces exactly one output token, possibly empty. -/
abbrev Motion (S X : Type) := S → Option X → X → S → Prop

inductive Tape (p : Motion S X) : S → List X → List X → S → Prop
  | done (v : S) : Tape p v [] [] v
  | spin {s u v : S} {xs ys : List X} {y : X} :
      p s none y u → Tape p u xs ys v → Tape p s xs (y::ys) v
  | next {s u v : S} {xs ys : List X} {x y : X} :
      p s (some x) y u → Tape p u xs ys v → Tape p s (x::xs) (y::ys) v

variable {p : Motion S X}

theorem Tape.length (h : Tape p s xs ys u) : xs.length ≤ ys.length := by
  induction h with
  | done => exact le_rfl
  | spin _ _ ih => exact ih.trans (Nat.le_succ _)
  | next _ _ ih => exact Nat.succ_le_succ ih

theorem Tape.append (h : Tape p s xs ys u) (w : Tape p u zs ws v) :
    Tape p s (xs ++ zs) (ys ++ ws) v := by
  induction h with
  | done => exact w
  | spin m _ ih => exact .spin m (ih w)
  | next m _ ih => exact .next m (ih w)

theorem Tape.take (h : Tape p s xs ys v) (j : ℕ) :
    ∃ i u, i ≤ xs.length ∧ Tape p s (xs.take i) (ys.take j) u ∧
      Tape p u (xs.drop i) (ys.drop j) v := by
  induction h generalizing j with
  | done s => exact ⟨0,s,le_rfl,by simp; exact .done _,by simp; exact .done _⟩
  | spin l t ih =>
    cases j with
    | zero => exact ⟨0,_,Nat.zero_le _,.done _,.spin l t⟩
    | succ j =>
      obtain ⟨i,w,o,b,c⟩ := ih j
      exact ⟨_,_,o,.spin l b,c⟩
  | next l t ih =>
    cases j with
    | zero => exact ⟨0,_,Nat.zero_le _,.done _,.next l t⟩
    | succ j =>
      obtain ⟨i,w,o,b,c⟩ := ih j
      exact ⟨_,_,Nat.succ_le_succ o,.next l b,c⟩

def Shows (f : Mem X) (xs : List X) := ∀ i (h : i < xs.length), f i = xs[i]

theorem Shows.take (h : Shows arr xs) (k : ℕ) : Shows arr (xs.take k) := by
  intro i u
  rw [List.getElem_take,h]

theorem Shows.shift (h : Shows arr xs) (k : ℕ) :
    Shows (fun i => arr (k+i)) (xs.drop k) := by
  intro i u
  rw [List.getElem_drop]
  exact h _ _

theorem Shows.nil (a : Mem X) : Shows a [] := fun _ h => False.elim (Nat.not_lt_zero _ h)

def Stream (B : ℕ) (xs : List (Mem X)) (buf : Mem X) (n : ℕ) (k : ℕ) : X :=
  if k < n then buf k else xs[(k-n)/B]?.getD buf ((k-n)%B)

def Match (B : ℕ) (l : List (Mem X)) (buf : Mem X) (n : ℕ) (xs : List X) :=
  Shows (Stream B l buf n) xs

def source (B : ℕ) (l : List (Mem X)) (buf : Mem X) (xs : List X) :=
  Match B l buf 0 xs

def extend (buf : Mem X) (n : ℕ) (arr : Mem X) (i : ℕ) :=
  if i < n then buf i else arr (i-n)

variable {l : List (Mem X)}

theorem stream_cons (h : 0 < B) :
    ∀ k, k < n+B+l.length*B →
      Stream B (arr::l) buf n k = Stream B l (extend buf n arr) (n+B) k := by
  intro k p
  by_cases v : k < n
  · simp [Stream,v,extend,show k < n+B by omega]
  by_cases w : k < n+B
  · simp [Stream,v,w,extend,Nat.div_eq_of_lt (show k-n < B by omega),
      Nat.mod_eq_of_lt (show k-n < B by omega)]
  have e : k-n = k-(n+B)+B := by omega
  have u : (k-(n+B))/B < l.length := by
    rw [Nat.div_lt_iff_lt_mul h];omega
  simp only [Stream,ite_eq_right v,ite_eq_right w,e,Nat.add_div_right _ h,
    Nat.add_mod_right,List.getElem?_cons_succ,List.getElem?_eq_getElem u,
    Option.getD_some]

end Flow

end NR15.Run
