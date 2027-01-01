import FastLDMI.HI.Code.Patch

/-! # Mask operations by explicit loops of bit instructions -/
namespace FastLDMI.HI.Code
open LDMI Finset Sum
open scoped symmDiff
variable {T I R U A : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem Lane.small (r : Lane T I R U) : (r.axis z).len < N := by
  cases r with
  | terminals =>
    simp only [Lane.axis,Axis.length_eq,size,V,Axes,Fintype.card_sum]
    omega
  | real => rw [Lane.axis,Axis.length_eq]; exact size.real
  | reserve => rw [Lane.axis,Axis.length_eq]; exact size.reserve
  | vertex => rw [Lane.axis,Axis.length_eq]; exact size.support

variable [Fintype U] [DecidableEq U]

def empty (A : Type) (r : Lane T I R U) :
    Plan z K (fun _ : A => (∅ : Finset U)) (fun _ => 20*N) := by
  let p : Cell z K (fun _ : A × U => False) 1 := .op .falsity
  apply (Plan.mask r p).fit
  · intro x; simp
  intro x
  have := r.small z
  omega

def singleton (r : Lane T I R U) :
    Plan z K (fun i : U => ({i} : Finset U)) (fun _ => 30*N) := by
  let a := Cell.left z K U U
  let b := Cell.right z K U U
  apply (Plan.mask r (b.isEq a r)).fit
  · intro i; ext; simp
  intro x
  have h := r.small z
  have k : (Atom.eq (z := z) (K := K) r).ticks ≤ 4 := by
    cases r <;> exact of_decide_eq_true rfl
  exact (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (show 1+1+2+(Atom.eq (z := z) (K := K) r).ticks+1+6 ≤ 15 by omega)) _) _).trans
      (by omega)

def insertMask (r : Lane T I R U) :
    Plan z K (fun p : U × Finset U => insert p.1 p.2) (fun _ => 60*N) := by
  let a := Cell.left z K (U × Finset U) U
  let i := Cell.right z K (U × Finset U) U
  let f := (i.isEq a.fst r).or (a.snd.has i r)
  apply (Plan.mask r (f.cap (m := 50) (by cases r <;> exact of_decide_eq_true rfl))).fit
  · intro x; ext; simp
  intro x
  have := r.small z
  omega

def eraseMask (r : Lane T I R U) :
    Plan z K (fun p : Finset U × U => p.1.erase p.2) (fun _ => 60*N) := by
  let a := Cell.left z K (Finset U × U) U
  let i := Cell.right z K (Finset U × U) U
  let f := (i.isEq a.snd r).not.and (a.fst.has i r)
  apply (Plan.mask r (f.cap (m := 50) (by cases r <;> exact of_decide_eq_true rfl))).fit
  · intro x; ext; simp
  intro x
  have := r.small z
  omega

def unionMask (r : Lane T I R U) :
    Plan z K (fun p : Finset U × Finset U => p.1 ∪ p.2) (fun _ => 60*N) := by
  let a := Cell.left z K (Finset U × Finset U) U
  let i := Cell.right z K (Finset U × Finset U) U
  let f := (a.fst.has i r).or (a.snd.has i r)
  apply (Plan.mask r (f.cap (m := 50) (of_decide_eq_true rfl))).fit
  · intro x; ext; simp
  intro x
  have := r.small z
  omega

def xorMask (r : Lane T I R U) :
    Plan z K (fun p : Finset U × Finset U => p.1 ∆ p.2) (fun _ => 60*N) := by
  let a := Cell.left z K (Finset U × Finset U) U
  let i := Cell.right z K (Finset U × Finset U) U
  let f := (a.fst.has i r).xor (a.snd.has i r)
  apply (Plan.mask r (f.cap (m := 50) (of_decide_eq_true rfl))).fit
  · intro x; ext; simp [Xor']; grind
  intro x
  have := r.small z
  omega

namespace Plan
variable {z K} {s t : A → Finset U} {a : A → U} {m n : A → ℕ}

def unite (p : Plan z K s m) (q : Plan z K t n) (r : Lane T I R U) :=
  (p.pair q).seq (unionMask z K r)
def insert (p : Plan z K a m) (q : Plan z K s n) (r : Lane T I R U) :=
  (p.pair q).seq (insertMask z K r)
def erase (p : Plan z K s m) (q : Plan z K a n) (r : Lane T I R U) :=
  (p.pair q).seq (eraseMask z K r)
def xor (p : Plan z K s m) (q : Plan z K t n) (r : Lane T I R U) :=
  (p.pair q).seq (xorMask z K r)

end Plan
end FastLDMI.HI.Code
