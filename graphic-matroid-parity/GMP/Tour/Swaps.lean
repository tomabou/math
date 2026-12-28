import GMP.Tour.Run

/-!
# Swapping successors of distinct endpoint tokens

Token ranks start at zero. The last token is a permanent marker, whose
successor is the first token. Every other changed successor is one end
of a swap specified by its two old ranks.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode

def leg (a : Points) (i : ℕ) :=
  let v := point a false (i/2)
  if i%2 = 0 then v.1 else v.2

def twin (i : ℕ) := if i%2 = 0 then i+1 else i-1

def altered (a : Points) (x : ℕ) := ∃ i < 2*a.size, leg a i = x

structure Swaps (L : ℕ) (next : ℕ → ℕ) (a : Points) : Prop where
  tour : Cycle L next
  marker : next (L-1) = 0
  fit : ∀ i < 2*a.size, leg a i + 1 < L
  unique : ∀ i < 2*a.size, ∀ j < 2*a.size, leg a i = leg a j → i = j
  link : ∀ i < 2*a.size, next (leg a i) = leg a (twin i) + 1
  fixed : ∀ x, x+1 < L → ¬ altered a x → next x = x+1

theorem twin_bound {i n : ℕ} (hi : i < 2*n) : twin i < 2*n := by
  unfold twin
  split <;> omega

theorem twin_twin (i : ℕ) : twin (twin i) = i := by
  unfold twin
  split <;> split <;> omega

theorem leg_left (a : Points) (i : ℕ) : leg a (2*i) = (point a false i).1 := by
  rw [leg,show 2*i/2 = i by omega,show 2*i%2 = 0 by omega,ite_eq_left rfl]

theorem leg_right (a : Points) (i : ℕ) : leg a (2*i+1) = (point a false i).2 := by
  rw [leg,show (2*i+1)/2 = i by omega,show (2*i+1)%2 = 1 by omega,ite_eq_right (by decide : (1 : ℕ) ≠ 0)]

namespace Swaps

def count (a : Points) := 2*a.size+1

def cut (a : Points) : ℕ → ℕ
  | 0 => 0
  | i+1 => leg a i + 1

def mate : ℕ → ℕ
  | 0 => 0
  | i+1 => twin i + 1

def key (a : Points) (j : ℕ) :=
  branch (Cost.eq j 0)
    (fun _ => ret 0)
    (fun _ =>
      Cost.bind (Cost.sub j 1) fun i =>
      Cost.bind (Cost.div i 2) fun k =>
      Cost.bind (Cost.read a k (0,0)) fun p =>
      Cost.bind (Cost.mod i 2) fun bit =>
      branch (Cost.eq bit 0) (fun _ => Cost.add p.1 1) (fun _ => Cost.add p.2 1))

def sibling (j : ℕ) :=
  branch (Cost.eq j 0)
    (fun _ => ret 0)
    (fun _ =>
      Cost.bind (Cost.mod j 2) fun bit =>
      branch (Cost.eq bit 0) (fun _ => Cost.sub j 1) (fun _ => Cost.add j 1))

theorem readKey {F : Type} [Field F] [DecidableEq F] : ReadDigit F key := by
  dsimp only [ReadDigit]
  certify_cost

variable {L i j : ℕ} {a : Points} {next : ℕ → ℕ}

theorem key_eq (a : Points) (j : ℕ) :
    (key a j).1 = cut a j ∧ (key a j).2 ≤ 13 := by
  cases j with
  | zero => exact ⟨rfl,(by decide : 2 ≤ 13)⟩
  | succ i =>
    by_cases even : i%2 = 0 <;>
      simp [key,branch,Cost.eq,Cost.bind,Cost.sub,Cost.div,Cost.read,Cost.mod,Cost.add,even,
        cut,leg,point]

theorem sibling_eq (j : ℕ) :
    (sibling j).1 = mate j ∧ (sibling j).2 ≤ 7 := by
  cases j with
  | zero => exact ⟨rfl,by decide⟩
  | succ i =>
    by_cases even : (i+1)%2 = 0 <;>
      simp [sibling,branch,Cost.eq,Cost.bind,Cost.mod,Cost.sub,Cost.add,even,mate,twin] <;>
      (first | omega | split <;> omega)

theorem bound (h : Swaps L next a) (hi : i < count a) : cut a i < L := by
  cases i with
  | zero => exact h.tour.pos
  | succ j => exact h.fit j (Nat.succ_lt_succ_iff.mp hi)

theorem inj (h : Swaps L next a) (hi : i < count a) (hj : j < count a)
    (eq : cut a i = cut a j) : i = j := by
  cases i <;> cases j <;> simp only [cut,Nat.succ_ne_zero,
    Nat.succ_inj,Nat.zero_ne_add_one] at eq ⊢
  · exact h.unique _ (Nat.succ_lt_succ_iff.mp hi) _ (Nat.succ_lt_succ_iff.mp hj) eq

theorem mate_bound (hi : i < count a) : mate i < count a := by
  cases i with
  | zero => exact Nat.zero_lt_succ _
  | succ i => exact Nat.succ_lt_succ (twin_bound (Nat.succ_lt_succ_iff.mp hi))

theorem mate_link (h : Swaps L next a) (hi : i < count a) (nz : i ≠ 0) :
    next (cut a i - 1) = cut a (mate i) := by
  cases i with
  | zero => exact (nz rfl).elim
  | succ i => exact h.link _ (Nat.succ_lt_succ_iff.mp hi)

end Swaps
end GMP.Tour
