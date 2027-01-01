import FastLDMI.HI.Code.Atom

/-!
# Scalar expressions with branching

The two indices give the mathematical result and a static upper
bound. Actual work is computed by the interpreter following precisely
the executed branches. Casting a result via pointwise equality and
widening a bound are proof operations, with no effect on that work.
-/
namespace FastLDMI.HI.Code
open LDMI Finset Sum

variable {T I R K A B C U : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]

inductive Cell (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K] :
    {A B : Type} → (A → B) → ℕ → Type 1 where
  | op {A B} {f : A → B} (a : Atom z K f) : Cell z K f a.ticks
  | pair {A B C n m} {f : A → B} {g : A → C} :
      Cell z K f n → Cell z K g m → Cell z K (fun x => (f x,g x)) (n+m+2)
  | seq {A B C n m} {f : A → B} {g : B → C} :
      Cell z K f n → Cell z K g m → Cell z K (fun x => g (f x)) (n+m+1)
  | branch {A B n m l} {p : A → Prop} [dp : DecidablePred p] {f g : A → B} :
      Cell z K p n → Cell z K f m → Cell z K g l →
      Cell z K (fun x => if p x then f x else g x) (n+m+l+1)
  | option {A B C n m l} {p : A → Option C} {f : A → B} {g : A × C → B} :
      Cell z K p n → Cell z K f m → Cell z K g l →
      Cell z K (fun x => match p x with | none => f x | some y => g (x,y)) (n+m+l+3)
  | cases {A B C D n m l} {p : A → C ⊕ D} {f : A × C → B} {g : A × D → B} :
      Cell z K p n → Cell z K f m → Cell z K g l →
      Cell z K (fun x => match p x with | inl y => f (x,y) | inr y => g (x,y)) (n+m+l+3)
  | cast {A B n} {f g : A → B} : Cell z K f n → (∀ x, f x = g x) → Cell z K g n
  | cap {A B n m} {f : A → B} : Cell z K f n → n ≤ m → Cell z K f m

variable [Field K] [DecidableEq K] {z : Schedule T I R} {n m : ℕ}

namespace Cell

def time {A B : Type} {f : A → B} {n : ℕ} (p : Cell z K f n) (x : A) : ℕ :=
  match p with
  | .op a => a.ticks
  | .pair s t => time s x + time t x + 2
  | .seq (f := g) s t => time s x + time t (g x) + 1
  | .branch (p := g) (dp := d) b s t => time b x + 1 + @ite ℕ (g x) (d x) (time s x) (time t x)
  | .option (p := g) b s t =>
    time b x + 3 + match g x with | none => time s x | some y => time t (x,y)
  | .cases (p := g) b s t =>
    time b x + 3 + match g x with | inl y => time s (x,y) | inr y => time t (x,y)
  | .cast s _ => time s x
  | .cap s _ => time s x

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem le {f : A → B} (p : Cell z K f n) (x : A) : p.time x ≤ n := by
  induction p with
  | op => rw [time]
  | pair a b s t =>
    rw [time]
    exact Nat.add_le_add_right (Nat.add_le_add (s _) (t _)) _
  | seq a b s t =>
    rw [time]
    exact Nat.add_le_add_right (Nat.add_le_add (s _) (t _)) _
  | branch a b c s t u =>
    rw [time]
    have := s x
    have := t x
    have := u x
    split <;> omega
  | option a b c s t u =>
    rw [time]
    have := s x
    split
    · have := t x; omega
    rename_i y _
    have := u (x,y); omega
  | cases a b c s t u =>
    rw [time]
    have := s x
    split
    · rename_i y _
      have := t (x,y); omega
    rename_i y _
    have := u (x,y); omega
  | cast _ _ s => rw [time]; exact s x
  | cap _ h s => rw [time]; exact (s x).trans h

end Cell
end FastLDMI.HI.Code
