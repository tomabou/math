import NR15.Run.Tape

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


variable {l : List (Mem X)}

theorem Match.attach (h : Match B (arr::l) buf n xs) (b : 0 < B)
    (a : xs.length ≤ n+(arr::l).length*B) :
    Match B l (extend buf n arr) (n+B) xs := by
  intro k hk
  rw [← stream_cons b k (by rw [List.length_cons,add_mul,one_mul] at a;omega)]
  exact h _ _

theorem Match.head (h : Match B l buf n xs) (p : i ≤ n) :
    Shows buf (xs.take i) := by
  intro k hk
  have t := h.take i k hk
  have z : k < n := by rw [List.length_take] at hk;omega
  rw [Stream,ite_eq_left z] at t
  exact t

def tail (buf : Mem X) (n c : ℕ) :=
  tab (buf 0) (n-c) (fun j => buf (c+j))

theorem Match.skip (h : Match B l buf n xs) (p : i ≤ n) (u : xs.length ≤ n+l.length*B) :
    Match B l (tail buf n i) (n-i) (xs.drop i) := by
  intro k hk
  rw [List.getElem_drop,← h]
  by_cases b : k < n-i
  · simp [Stream,b,show i+k < n by omega,tail]
  have e : i+k-n = k-(n-i) := by omega
  have o : (k-(n-i))/B < l.length := by
    have m : k < xs.length-i := by simpa using hk
    have z : 0 < B := by
      by_contra! t
      have : B = 0 := by omega
      rw [this,mul_zero] at u
      omega
    rw [Nat.div_lt_iff_lt_mul z]
    omega
  simp only [Stream,ite_eq_right b,ite_eq_right (show ¬i+k<n by omega),e,
    List.getElem?_eq_getElem o,Option.getD_some]

theorem source.join (u : Shows arr (xs.take B)) (h : source B l buf (xs.drop B))
    (b : 0 < B) : source B (arr::l) buf xs := by
  intro k hk
  by_cases e : k < B
  · simp only [Stream,Nat.not_lt_zero,↓reduceIte,tsub_zero,Nat.div_eq_of_lt e,
      Nat.mod_eq_of_lt e,List.getElem?_cons_zero,Option.getD_some]
    have t := u k (by rw [List.length_take];omega)
    rwa [List.getElem_take] at t
  have t := h (k-B) (by rw [List.length_drop];omega)
  rw [List.getElem_drop] at t
  have a : Stream B (arr::l) buf 0 k = Stream B l buf 0 (k-B) := by
    simp only [Stream,Nat.not_lt_zero,↓reduceIte,tsub_zero]
    have d : k/B = (k-B)/B+1 := by
      nth_rw 1 [← Nat.sub_add_cancel (show B ≤ k by omega)]
      rw [Nat.add_div_right _ b]
    have m : k%B = (k-B)%B := by
      nth_rw 1 [← Nat.sub_add_cancel (show B ≤ k by omega)]
      rw [Nat.add_mod_right]
    rw [d,m,List.getElem?_cons_succ]
  rw [a,t]
  congr 1
  omega

theorem source.empty (B : ℕ) (l : List (Mem X)) (buf : Mem X) :
    source B l buf [] := Shows.nil _

end Flow

end NR15.Run
