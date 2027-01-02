import NR15.Root.HiRain
import NR53.BalanceLapse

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

variable {h₀ : ℕ} {f' g' : Replace.Packet F} {z : Mem ℕ}
open Matrix NR53.Skew.Hubs
variable {C : Matrix (Fin n) (Fin n) F} {W : Grid F}

open NR53.Phys.Reader.Collect.Balance NR53.Branched.Restart
variable {t₀ : Replace.Packet F} {Z : Mem (Pile F)}

def stepAge (f : Replace.Packet F) (x : Cabinet F) (d : ℕ)
    (p : Mem ℕ) (a : Mem ℤ) (i : ℕ) :=
  if d < Level.depth x i then
    a i + (f.2.1.2 (p (Level.label x i d) - 1)).2.2.2.1
  else a i

def ages (n : ℕ) (x : Cabinet F) (f t : Replace.Packet F) :=
  scan (fun _ => (0:ℤ))
    (fun d a => tab 0 n (stepAge f x d (pointer n x t d) a))

namespace Panorama
variable (pa : Panorama n h₀ x f g t₀)
include pa

theorem age_point (e : k ≤ U) (i : Fin n) :
    ages n x (clearPacket f) t₀ (count f i U - count f i k) i.val = suffix f i.val k := by
  induction e using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self,suffix_end];rfl
  | @of_succ k b ih =>
    rw [suffix_succ]
    by_cases m : i ∈ P k
    · rw [ite_eq_left (show (f.2.1.2 k).2.2.2.2 i.val = true from m)]
      have q := tier_eq pa.left.law.marked b m
      have u := up m b
      have e₁ : count f i U - count f i k = above f i U k + 1 := by omega
      rw [e₁]
      change tab 0 n (stepAge (clearPacket f) x (above f i U k)
        (pointer n x t₀ (above f i U k))
        (ages n x (clearPacket f) t₀ (above f i U k))) i.val = _
      obtain ⟨w,v⟩ := points pa.dup pa.book pa.pass pa.left.law b q m
      change ages n x (clearPacket f) t₀ (above f i U k) i.val = suffix _ _ _ at ih
      rw [tab_in _ _ i.isLt,stepAge,ite_eq_left w,v,Nat.add_sub_cancel,ih]
      rfl
    rw [ite_eq_right (show ¬(f.2.1.2 k).2.2.2.2 i.val = true from m),add_zero]
    rw [equal m] at ih
    exact ih

theorem age_here (e : k < U) (m : i ∈ P k) (v : tier n f k = d) :
    ages n x (clearPacket f) t₀ d i.val = suffix f i.val (k+1) ∧
    ages n x (clearPacket f) t₀ (d+1) i.val = suffix f i.val k := by
  have q := (tier_eq pa.left.law.marked e m).symm.trans v
  have u := up m e
  rw [← q,← show count f i U - count f i k = above f i U k + 1 by omega]
  exact ⟨pa.age_point e i,pa.age_point e.le i⟩

end Panorama

def signals (n : ℕ) (Z : Mem (Pile F)) (a : Mem ℤ) :=
  tab 0 n (fun i => NR53.Phys.Reader.Collect.Balance.probe (Z i) (a i))

def deltaPair (f : Replace.Packet F) (i k : ℕ) (a b : Mem F) :=
  let v := b i - a i
  if i = named f k then (i,0) else if v = 0 then (i,0) else (named f k,v)

theorem measure_pair (y₀ : Proper n f) (e : k < U) (m : i ∈ P k) (u : Uses n f Z)
    {a b : Mem ℤ} (w : a i.val = suffix f i.val (k+1)) (v : b i.val = suffix f i.val k) :
    deltaPair (clearPacket f) i.val k (signals n Z a) (signals n Z b) = contact f i.val k 1 := by
  have r : named (clearPacket f) k = (f.2.1.2 k).1 := rfl
  by_cases p : i.val = (f.2.1.2 k).1
  · rw [deltaPair,r]
    have h : i = H k := Fin.ext (p.trans (known y₀.marked e).2)
    have t : (item f k i.val).2.2 = 0 := by rw [← offset y₀.marked e,h,y₀.off _ e]
    rw [ite_eq_left p,contact];simp [t]
  obtain ⟨xs,t,j⟩ := u
  have h := j i
  have y := suffix_end f i.val
  rw [t.1] at y
  rw [← y] at h
  have d := by_slot t.2 h (e.trans_eq t.1) m p
  simp only [deltaPair,signals,tab_in _ _ i.isLt,w,v,d,clearPacket,p,ite_false,contact,named,item,
    sub_zero,one_mul]


def readPair (x : Cabinet F) (f : Replace.Packet F) (p : Mem ℕ) (d : ℕ)
    (u v : Mem F) (i : ℕ) : ℕ × F :=
  if d < Level.depth x i then
    deltaPair f i (p (Level.label x i d) - 1) u v
  else (i,0)

def sparseColumn (n : ℕ) (x : Cabinet F) (f t : Replace.Packet F) (Z : Mem (Pile F)) (d : ℕ) :=
  tab (0,0) n (readPair x f (pointer n x t d) d
    (signals n Z (ages n x f t d)) (signals n Z (ages n x f t (d+1))))

def sparseUp (n h : ℕ) (x : Cabinet F) (f t : Replace.Packet F) (Z : Mem (Pile F)) (W : Grid F) :=
  scan W (fun d A₁ => paint n h A₁ (sparseColumn n x f t Z d))

def sparseShade (n h : ℕ) (x : Cabinet F) (f t : Replace.Packet F)
    (Z : Mem (Pile F)) (W : Grid F) (c : Mem F) :=
  finalTable n h (downward n h x t 6 (sparseUp n h x f t Z W 6)) c

namespace Panorama
variable (pa : Panorama n h₀ x f g t₀) (u₀ : Uses n f Z)
include pa u₀

theorem sparse_here (d : ℕ) (i : Fin n) :
    readPair x (clearPacket f) (pointer n x t₀ d) d
      (signals n Z (ages n x (clearPacket f) t₀ d))
      (signals n Z (ages n x (clearPacket f) t₀ (d+1))) i.val =
        look x f (pointer n x t₀ d) d 1 i.val := by
  unfold readPair look
  by_cases m : Trace f i d U
  · obtain ⟨k,e,r,a⟩ := m
    obtain ⟨h,b⟩ := points pa.dup pa.book pa.pass pa.left.law e a r
    obtain ⟨w,v⟩ := pa.age_here e r a
    rw [ite_eq_left h,ite_eq_left h,b,Nat.add_sub_cancel]
    exact measure_pair pa.left.law e r u₀ w v
  rw [ite_eq_right (miss pa.book pa.pass pa.left.law m),ite_eq_right (miss pa.book pa.pass pa.left.law m)]

theorem sparse_eq (d : ℕ) :
    sparseColumn n x (clearPacket f) t₀ Z d = column n x f t₀ d 1 := by
  funext j
  rw [sparseColumn,column,slice,tab,tab]
  split
  next a => exact pa.sparse_here u₀ d ⟨j,a⟩
  rfl

theorem sparse_up (d : ℕ) :
    sparseUp n h₀ x (clearPacket f) t₀ Z W d = upward n h₀ x f t₀ W d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change paint n h₀ (sparseUp n h₀ x (clearPacket f) t₀ Z W d) (sparseColumn _ _ _ _ _ _) =
      paint n h₀ (upward n h₀ x f t₀ W d) (column _ _ _ _ _ _)
    rw [ih,pa.sparse_eq u₀]

theorem sparse_result (e : Shows h₀ C W) (c : Mem F) :
    Uncut.Depicts h₀ (cut c (transfer n f g 6 C)) (fun i => c i.val)
      (sparseShade n h₀ x (clearPacket f) t₀ Z W c) := by
  rw [sparseShade,pa.sparse_up u₀]
  exact pa.surface e c

end Panorama
end Logbook
end NR15.Root.High
