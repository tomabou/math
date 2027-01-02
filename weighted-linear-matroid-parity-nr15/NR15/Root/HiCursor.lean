import NR15.Root.HiBand

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

open NR15.Ridge
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
variable {r d : ℕ}


open NR53.Wedge NR53.Skew NR53.Wedge.Spin NR53.Phys.Reader NR53.Phys.Reader.Collect
variable [NeZero n] {I : Set ℕ} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
local notation "H" => Old.pin n f
local notation "D" => Old.delta n f
local notation "A" => Old.advance n f

variable {b₀ : F} {h : Proper n f}

variable {u : Mem ℕ} {p₀ : ℕ → ℕ} {y₀ : Replace.Packet F}

def collect (p₀ : ℕ → ℕ) (u : Mem ℕ) :=
  scan (fun _ => (0:ℕ)) (fun k z => if k+1 < u (p₀ k) then store z (p₀ k) (k+1) else z)

theorem collect_eq (e : k+1 < u (p₀ k)) (w : k < l)
    (r : ∀ t, k < t → t < l → p₀ t = p₀ k → ¬t + 1 < u (p₀ t)) :
    collect p₀ u l (p₀ k) = k+1 := by
  induction l with
  | zero => omega
  | succ l ih =>
    have q : collect p₀ u (l+1) =
        if l+1 < u (p₀ l) then store (collect p₀ u l) (p₀ l) (l+1) else collect p₀ u l := rfl
    rw [q]
    rcases (Nat.le_of_lt_succ w).eq_or_lt with rfl|v
    · rw [ite_eq_left e,store_same]
    specialize ih v (fun t h m => r t h (Nat.lt_succ_of_lt m))
    split
    next m =>
      have t : p₀ k ≠ p₀ l := fun a => r _ v (Nat.lt_succ_self l) a.symm m
      rw [store_other _ _ t,ih]
    exact ih

def named (f : Replace.Packet F) (k : ℕ) := (f.2.1.2 k).1

def Knows (n : ℕ) [NeZero n] (f : Replace.Packet F) (u : Mem ℕ) (d : ℕ) :=
  ∀ k < f.1, k+1 < u (named f k) ↔ d ≤ tier n f k

theorem equal_names (a₀ : Marked n f U) (e : k < U) (w : l < U) (q : named f k = named f l) :
    H k = H l := Fin.ext ((known a₀ e).2.symm.trans (q.trans (known a₀ w).2))

theorem locate (a₀ : Marked n f U) (r : Knows n f u d) (e : k < U) (q : tier n f k = d) :
    collect (named f) u U (named f k) = k+1 := by
  apply collect_eq ((r k e).mpr q.ge) e
  intro t v w h z
  have m := (known a₀ w).1
  rw [equal_names a₀ w e h] at m
  exact (r t w).mp z |>.not_gt ((tier_lt a₀ e w (known a₀ e).1 m).mpr v |>.trans_eq q)

def advance (x : Cabinet F) (d : ℕ) (u v : Mem ℕ) (i : ℕ) :=
  if d < Level.depth x i ∧ Level.label x i d = i then v i else u i

def progress (n : ℕ) (x : Cabinet F) (d : ℕ) (u v : Mem ℕ) := tab 0 n (advance x d u v)

def cursor (n : ℕ) (x : Cabinet F) (f : Replace.Packet F) :=
  scan (fun _ => f.1+1)
    (fun d z => progress n x d z (collect (named f) z f.1))

def pointer (n : ℕ) (x : Cabinet F) (f : Replace.Packet F) (d : ℕ) :=
  collect (named f) (cursor n x f d) f.1

theorem hit (c : Catalog n x f) (e : k < U) (q : tier n f k = d) (m : i ∈ P k) :
    d < Level.depth x i.val ∧ Level.label x i.val d = named f k := by
  have r := (tier_eq c.marked e m).symm.trans q
  rw [← r]
  exact ⟨c.bound e m,(c.position e m).symm⟩

theorem step_cursor (c : Catalog n x f) (r : Knows n f u d) :
    Knows n f (progress n x d u (collect (named f) u U)) (d+1) := by
  intro k e
  have m := (known c.marked e).1
  have q : named f k = (H k).val := (known c.marked e).2
  rw [progress,tab_in _ _ (q.trans_lt (H k).isLt),advance]
  split
  next a =>
    rw [q] at a
    obtain ⟨l,v,s,p⟩ := c.row _ a.1
    have g := (tier_eq c.marked v s).trans p
    have y := (hit c v g s).2.symm.trans (a.2.trans q.symm)
    rw [← y,locate c.marked r v g,Nat.succ_lt_succ_iff]
    exact ((tier_lt c.marked e v m s).symm.trans (by rw [g];rfl))
  next a =>
    have y : tier n f k ≠ d := by
      intro t
      obtain ⟨u,v⟩ := hit c e t m
      rw [q] at a
      exact a ⟨u,v.trans q⟩
    rw [r _ e];omega

theorem correct_cursor (c : Catalog n x f) (d : ℕ) : Knows n f (cursor n x f d) d := by
  induction d with
  | zero =>
    intro k e
    exact iff_of_true (Nat.succ_lt_succ e) (Nat.zero_le _)
  | succ d ih => exact step_cursor c ih

theorem pointer_ok (c : Catalog n x f) (e : k < U) (q : tier n f k = d) (m : i ∈ P k) :
    pointer n x f d (Level.label x i.val d) = k+1 := by
  rw [(hit c e q m).2]
  exact locate c.marked (correct_cursor c d) e q

theorem collect_congr {p q : ℕ → ℕ} (e : ∀ k < l, p k = q k) :
    collect p u l = collect q u l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    specialize ih (fun k b => e k (Nat.lt_succ_of_lt b))
    have y := e l (Nat.lt_succ_self l)
    change (if l+1 < u (p l) then store (collect p u l) (p l) (l+1) else collect p u l) =
      (if l+1 < u (q l) then store (collect q u l) (q l) (l+1) else collect q u l)
    rw [ih,y]

theorem pointer_congr (n : ℕ) (x : Cabinet F) (d : ℕ)
    (u : U = V) (e : ∀ k < U, named f k = named g k) :
    pointer n x f d = pointer n x g d := by
  have v (w : Mem ℕ) : collect (named f) w U = collect (named g) w V := by
    rw [← u]
    exact collect_congr e
  have q : cursor n x f d = cursor n x g d := by
    induction d with
    | zero => simp [cursor,scan,u]
    | succ d ih =>
      change progress _ _ _ (cursor n x f d) (pointer n x f d) =
        progress _ _ _ (cursor n x g d) (pointer n x g d)
      rw [pointer,pointer,ih,v]
  rw [pointer,pointer,q,v]

end Logbook
end NR15.Root.High
