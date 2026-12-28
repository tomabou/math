import Mathlib.Data.List.Forall2
import GMP.Queries.Anchor.Tree
import GMP.Queries.Keys.Expansion

/-!
# Row-major addressing of a fixed Cartesian product

The seed identifies the channel and an end. Every digit indexes
a quantile refined by past cuts. The bound K times R to the
template width concerns the address space. The template width is
fixed independently of the instance and every multiplication is paid.
-/

namespace GMP.Queries.Anchor

open Keys.Index (addr_unique addr_limit)

def offset (R : ℕ) (f : ℕ → ℕ) : (d : ℕ) → ℕ → Tuple d → ℕ
  | 0, k, x => k*R + f x
  | d+1, k, x => offset R f d (offset R f d k x.1) x.2

def Fits (R : ℕ) (f : ℕ → ℕ) (d : ℕ) (x : Tuple d) :=
  ∀ a ∈ tokens d x, f a < R

variable {R d c k l : ℕ} {x y : Tuple d} {f g : ℕ → ℕ}

theorem fits_iff {x : Tuple (d+1)} :
    Fits R f (d+1) x ↔ Fits R f d x.1 ∧ Fits R f d x.2 := List.forall_mem_append

theorem Fits.bound (a : Fits R f d x) (small : k < c) :
    offset R f d k x < c * R^(2^d) := by
  induction d generalizing k c with
  | zero =>
    rw [offset,pow_zero,pow_one]
    exact (addr_limit (a x List.mem_cons_self) k).trans_le (Nat.mul_le_mul_right R small)
  | succ d ih =>
    obtain ⟨l,r⟩ := fits_iff.mp a
    rw [offset,pow_succ 2 d,Nat.mul_two,pow_add,← Nat.mul_assoc]
    exact ih r (ih l small)

theorem recover (a : Fits R f d x) (b : Fits R g d y)
    (e : offset R f d k x = offset R g d l y) :
    k = l ∧ List.Forall₂ (fun i j => f i = g j) (tokens d x) (tokens d y) := by
  induction d generalizing k l with
  | zero =>
    simp only [offset] at e
    obtain ⟨s,eq⟩ := addr_unique (a x List.mem_cons_self) (b y List.mem_cons_self) e
    exact ⟨s,.cons eq .nil⟩
  | succ d ih =>
    obtain ⟨a₁,a₂⟩ := fits_iff.mp a
    obtain ⟨b₁,b₂⟩ := fits_iff.mp b
    rw [offset,offset] at e
    obtain ⟨l,r⟩ := ih a₂ b₂ e
    obtain ⟨eq,p⟩ := ih a₁ b₁ l
    exact ⟨eq,List.rel_append p r⟩

theorem offset_congr (e : ∀ i ∈ tokens d x, f i = g i) (k : ℕ) (R : ℕ) :
    offset R f d k x = offset R g d k x := by
  induction d generalizing k with
  | zero => exact congrArg (_ + ·) (e x List.mem_cons_self)
  | succ d ih =>
    rw [offset,offset,ih (x := x.1) (fun i hi => e i (List.mem_append.mpr (.inl hi)))]
    exact ih (x := x.2) (fun i hi => e i (List.mem_append.mpr (.inr hi))) _

end GMP.Queries.Anchor
