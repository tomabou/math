import NR15.Flag.Stars
import NR15.Flag.Circuit
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Each side arm gets a distinct variable, even when identifiers are
reused at different stars. A further grading variable counts used stars.
This module relates the two-variable-level coefficients to *individual*
legal choices. Cancellations across different choices cannot obscure
a particular response. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Pf.Tag
open Polynomial Finset
variable {I F : Type*} [CommRing F]

structure Raw (I : Type*) where
  hub : I
  arms : Finset I

abbrev Key (I : Type*) := ℕ × I
abbrev Powers (I : Type*) := Key I →₀ ℕ
abbrev Base (I F : Type*) [CommRing F] := MvPolynomial (Key I) F
abbrev Series (I F : Type*) [CommRing F] := Polynomial (Base I F)
def bit (n : ℕ) (a : I) : Powers I := Finsupp.single (n,a) 1
def weight (F : Type*) [CommRing F] (n : ℕ) (a : I) : Series I F :=
  X * C (MvPolynomial.X (n,a))

def mark (F : Type*) [CommRing F] (s : Raw I) (n : ℕ) : Star I (Series I F) :=
  ⟨s.hub,s.arms,weight F n⟩

def stars (F : Type*) [CommRing F] : List (Raw I) → List (Star I (Series I F))
  | [] => []
  | s::ss => mark F s ss.length :: stars F ss

/-- Monomial and homogeneous degree belonging to a concrete choice. -/
inductive Pick : List (Raw I) → List I → ℕ → Powers I → Prop where
  | empty : Pick [] [] 0 0
  | skip {ss l m e} (s : Raw I) (u : Pick ss l m e) : Pick (s::ss) l m e
  | use {ss l m e} (s : Raw I) {a} (h : a ∈ s.arms) (u : Pick ss l m e) :
      Pick (s::ss) (s.hub::a::l) (m+1) (bit ss.length a + e)

variable {ss : List (Raw I)} {s : Raw I} {t l : List I} {m n k : ℕ} {e d : Powers I} {a : I}

theorem Pick.legal (u : Pick ss l m e) (F : Type*) [CommRing F] : Choices (stars F ss) l := by
  induction u with
  | empty => exact .empty
  | skip _ _ ih => exact .omitStar _ ih
  | use _ h _ ih => exact .take _ h ih

theorem Pick.length (u : Pick ss l m e) : l.length = 2*m := by
  induction u with
  | empty => rfl
  | skip _ _ ih => exact ih
  | use _ _ _ ih => simp only [List.length_cons]; omega

theorem Pick.low (u : Pick ss l m e) (h : ss.length ≤ n) (a : I) : e (n,a) = 0 := by
  induction u with
  | empty => rfl
  | skip s u ih =>
    rw [List.length_cons] at h
    exact ih (by omega)
  | @use ss l m e s b hb u ih =>
    rw [List.length_cons] at h
    have neq : (n,a) ≠ (ss.length,b) := by simp; omega
    rw [Finsupp.add_apply, bit, Finsupp.single_eq_of_ne neq,ih (by omega),zero_add]

def read (p : Series I F) (k : ℕ) (d : Powers I) := (p.coeff k).coeff d

theorem read_mul (a : I) (p : Series I F) (e : Powers I) (k n : ℕ) :
    read (weight F n a * p) (k+1) (bit n a + e) = read p k e := by
  rw [read,weight,mul_assoc,coeff_X_mul,coeff_C_mul,bit,MvPolynomial.coeff_X_mul]
  rfl

theorem read_missing (p : Series I F) (k : ℕ) (h : d (n,a) = 0) :
    read (weight F n a * p) k d = 0 := by
  classical
  cases k with
  | zero => rw [read,weight,mul_assoc,coeff_X_mul_zero,AddMonoidAlgebra.coeff_zero]; rfl
  | succ k =>
    rw [read,weight,mul_assoc,coeff_X_mul,coeff_C_mul,MvPolynomial.coeff_X_mul']
    simp [Finsupp.mem_support_iff,h]

def Clear (n : ℕ) (e : Powers I) := ∀ i < n, ∀ a, e (i,a) = 0

def Fresh (n : ℕ) (f : Form I (Series I F)) :=
  ∀ t k d, read (f t) k d ≠ 0 → Clear n d

variable {f : Form I (Series I F)}

theorem read_add (s : Raw I) (n k : ℕ) (t : List I) (d : Powers I) :
    read ((mark F s n).add f t) k d = read (f t) k d +
      ∑ a ∈ s.arms, read (weight F n a * f (s.hub::a::t)) k d := by
  simp only [mark,Star.add,read,coeff_add,finsetSum_coeff,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_sum]

theorem Fresh.next (h : Fresh (n+1) f) (s : Raw I) : Fresh n ((mark F s n).add f) := by
  classical
  intro t k d v i hi a
  rw [read_add] at v
  by_contra hn
  have zero : read (f t) k d = 0 := by
    by_contra ne
    exact hn (h _ _ _ ne _ (by omega) a)
  apply v
  rw [zero,zero_add]
  apply sum_eq_zero
  intro b _
  cases k with
  | zero => rw [read,weight,mul_assoc,coeff_X_mul_zero,AddMonoidAlgebra.coeff_zero]; rfl
  | succ k =>
    rw [read,weight,mul_assoc,coeff_X_mul,coeff_C_mul,MvPolynomial.coeff_X_mul']
    split
    · by_contra ne
      have v := h (s.hub::b::t) k (d - bit n b) ne i (by omega) a
      have neq : (i,a) ≠ (n,b) := by simp [hi.ne]
      rw [Finsupp.tsub_apply,bit,Finsupp.single_eq_of_ne neq,Nat.sub_zero] at v
      exact hn v
    · rfl

theorem skip (h : Clear (n+1) d) (s : Raw I) (k : ℕ) (t : List I) :
    read ((mark F s n).add f t) k d = read (f t) k d := by
  rw [read_add]
  exact add_eq_left.mpr (sum_eq_zero fun a _ => read_missing _ k (h n (by omega) a))

theorem use (h : Fresh (n+1) f) (c : Clear (n+1) d) (ha : a ∈ s.arms) (k : ℕ) (t : List I) :
    read ((mark F s n).add f t) (k+1) (bit n a + d) = read (f (s.hub::a::t)) k d := by
  have z : read (f t) (k+1) (bit n a + d) = 0 := by
    by_contra ne
    have v := h _ _ _ ne n (by omega) a
    rw [Finsupp.add_apply,bit,Finsupp.single_eq_same] at v
    omega
  rw [read_add,z,zero_add,sum_eq_single_of_mem a ha,read_mul]
  intro b _ neq
  apply read_missing
  have x : (n,b) ≠ (n,a) := by simp [neq]
  rw [Finsupp.add_apply,bit,Finsupp.single_eq_of_ne x,c n (by omega) b,zero_add]

theorem read_process (p : Pick ss l m e) (v : Fresh ss.length f)
    (c : Clear ss.length d) (k : ℕ) (t : List I) :
    read (process f (stars F ss) t) (m+k) (e+d) = read (f (l++t)) k d := by
  induction p generalizing f k d with
  | empty => simp [stars,process]
  | @skip ss l m e s p ih =>
    rw [List.length_cons] at c v
    have b : Clear ss.length d := fun i hi => c i (by omega)
    rw [stars,process,ih (v.next s) b,skip c]
  | @use ss l m e s a ha p ih =>
    rw [List.length_cons] at c v
    have b : Clear ss.length (bit ss.length a+d) := by
      intro i hi u
      have x : (i,u) ≠ (ss.length,a) := by simp [hi.ne]
      rw [Finsupp.add_apply,bit,Finsupp.single_eq_of_ne x,c i (by omega) u,zero_add]
    rw [stars,process,show m+1+k = m+(k+1) by omega,
      show bit ss.length a+e+d = e+(bit ss.length a+d) by ac_rfl,
      ih (v.next s) b,use v c ha]
    rfl

def const (I : Type*) (x : F) : Series I F := C (MvPolynomial.C x)

theorem const_read (x : F) : read (const I x) 0 0 = x := by
  classical
  simp [const,read,MvPolynomial.coeff_C]

theorem const_fresh (f : Form I F) (n : ℕ) :
    Fresh n (fun l => const I (f l)) := by
  intro t k d h i hi a
  have z : d = 0 := by
    by_contra ne
    apply h
    change read (const I (f t)) k d = 0
    rw [read,const,coeff_C]
    split
    · exact MvPolynomial.coeff_C_of_ne_zero ne _
    · rfl
  rw [z]
  rfl

theorem recover (p : Pick ss l m e) (f : Form I F) (t : List I) :
    read (process (fun u => const I (f u)) (stars F ss) t) m e = f (l++t) := by
  have b := read_process p (const_fresh f _) (show Clear ss.length 0 from fun _ _ _ => rfl) 0 t
  simpa only [Nat.add_zero,add_zero,const_read] using b

end NR15.Flag.Pf.Tag
