import Rank2.Reduce.Layout
import Rank2.Forest.Memory

/-! Quantitative invariants for online reuse. A stripe has k levels
and a request contributes at most twice k squared sites. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}

def slots (k : ℕ) := 64*k^4
def packet (k : ℕ) := 2*k^2
def strip (k : ℕ) := packet k*k
def mass (k : ℕ) := 8*(5+Nat.log 2 (slots k))
def ticket (k : ℕ) := (strip k+strip k)*mass k
def credit (k : ℕ) := 2*ticket k
def bank (k : ℕ) := k*credit k
def rate (k : ℕ) := ticket k+credit k
abbrev Archive (k : ℕ) := Memory (slots k) 2

theorem cost_max (Y : Archive k) : Y.potential ≤ bank k := by
  apply Y.potential_le.trans
  unfold bank credit ticket strip packet mass slots
  exact le_of_eq (by ring)

theorem mass_pos (k : ℕ) : 0 < mass k := by unfold mass; omega

theorem budget (hk : 0 < k) : (k+2)*ticket k + bank k ≤ slots k * mass k := by
  have h₃ : k^3 ≤ k^4 := Nat.pow_le_pow_right hk (by decide)
  have he := Nat.mul_le_mul_right (mass k) h₃
  unfold bank credit ticket strip packet slots
  ring_nf at he ⊢; omega

theorem union_size {a b : ℕ} (hP : P.card ≤ a) (hS : S.card ≤ b) : (P ∪ S).card ≤ a+b :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add hP hS)

theorem group_limit (hk : 0 < k) (hr : r*k ≤ k^2+1) : r ≤ k+1 := by
  by_contra! he
  have hl := Nat.mul_le_mul_right k (show k+2 ≤ r by omega)
  nlinarith

structure Cell (m k : ℕ) where
  table : Layout m (slots k)
  mem : Archive k

namespace Cell
variable {c c' : Cell m k}

def Bound (c : Cell m k) (level : ℕ) :=
  c.table.area.card*mass k + c.mem.potential ≤ level*ticket k+bank k

def blank (m k : ℕ) : Cell m k := ⟨Layout.empty m _,Memory.empty _ 2⟩

theorem blank_bound (m k : ℕ) : (blank m k).Bound 0 := by
  simp only [Bound,blank,Layout.empty_area,Finset.card_empty,zero_mul,zero_add]
  exact cost_max _

structure Follows (c c' : Cell m k) : Prop where
  size : c'.table.area.card ≤ c.table.area.card + (strip k + strip k)
  extendsTable : c.table.Extends c'.table
  le : c'.mem.potential ≤ c.mem.potential

theorem Bound.fits (hc : c.Bound r) (hk : 0 < k) (hr : r ≤ k+1)
    (hs : S.card ≤ strip k + strip k) : (c.table.area ∪ S).card ≤ slots k := by
  apply (union_size le_rfl hs).trans
  apply Nat.le_of_mul_le_mul_right _ (mass_pos k)
  rw [Nat.add_mul]
  apply le_trans _ (budget hk)
  rw [show k+2=k+1+1 by omega,Nat.succ_mul]
  have hx := Nat.mul_le_mul_right (ticket k) hr
  change _ + ticket k ≤ _
  unfold Bound at hc
  omega

theorem Follows.bound (hh : c.Follows c') (hc : c.Bound r) : c'.Bound (r+1) := by
  have hs := Nat.mul_le_mul_right (mass k) hh.size
  rw [Nat.add_mul] at hs
  have ht := hh.le
  unfold Bound at hc ⊢
  rw [Nat.succ_mul]
  change _ ≤ _ + ticket k at hs
  omega

theorem Follows.heavy (hh : c.Follows c') (hc : c.Bound r)
    (he : ticket k ≤ c.mem.potential - c'.mem.potential) : c'.Bound r := by
  have hs := Nat.mul_le_mul_right (mass k) hh.size
  rw [Nat.add_mul] at hs
  change _ ≤ _ + ticket k at hs
  have ht := hh.le
  unfold Bound at hc ⊢
  omega
end Cell
end Rank2.Local.History
