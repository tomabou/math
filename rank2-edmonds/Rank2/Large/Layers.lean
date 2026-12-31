import Rank2.Large.AllBatches

/-! The sequence of level states, represented by nested pairs on
the machine. No data movement is needed to access the next level.
The work for delayed pivots and independent columns telescopes
separately at every level. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule Bank LevelKernels

inductive Series (A : Type) : ℕ → Type where
  | nil : Series A 0
  | cons {n : ℕ} : A → Series A n → Series A (n+1)

namespace Series
variable {A : Type} {n : ℕ}

def head : Series A (n+1) → A
  | .cons a _ => a

def tail : Series A (n+1) → Series A n
  | .cons _ t => t

def replicate (a : A) : (n : ℕ) → Series A n
  | 0 => .nil
  | n+1 => .cons a (replicate a n)

end Series

abbrev Layers (B T K : Type) [Field K] (m s : ℕ) := Series (Shelf B T K m s)
abbrev MasksAt (B : Type) (m : ℕ) := Series (Labels B m)

namespace Layers
variable {B T K : Type} [Field K] [Fintype B] [Fintype T]
  {m s n a N t : ℕ} {S S' S'' : B → Finset T}
  {x y z : Layers B T K m s n}

def Tape (B T : Type) (m s : ℕ) : ℕ → Wire
  | 0 => UnitW
  | n+1 => Both (Layer B T m s) (Tape B T m s n)

def tape : {n : ℕ} → Layers B T K m s n → Tape B T m s n K
  | _, .nil => ()
  | _, .cons h x => (h.tape,tape x)

def masks : {n : ℕ} → Layers B T K m s n → MasksAt B m n
  | _, .nil => .nil
  | _, .cons h x => .cons h.J (masks x)

def common : {n : ℕ} → Layers B T K m s n → Submodule K (Line m → K)
  | _, .nil => ⊤
  | _, .cons h x => h.V ⊓ common x

inductive Grows : {n : ℕ} → Layers B T K m s n → Layers B T K m s n → Prop where
  | nil : Grows .nil .nil
  | cons {k : ℕ} {x y : Layers B T K m s k} {h i : Shelf B T K m s} :
      Shelf.Grows h i → Grows x y → Grows (.cons h x) (.cons i y)

omit [Fintype B] [Fintype T] in
theorem Grows.refl (x : Layers B T K m s n) : Grows x x := by
  induction x with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.refl _) ih

omit [Fintype B] [Fintype T] in
theorem Grows.trans (h : Grows x y) (k : Grows y z) : Grows x z := by
  induction h with
  | nil => exact k
  | cons hh _ ih =>
    cases k with
    | cons kk kh => exact .cons (hh.trans kk) (ih kh)

omit [Fintype B] [Fintype T] in
theorem Grows.mono (h : Grows x y) : common x ≤ common y := by
  induction h with
  | nil => exact le_rfl
  | cons hh _ ih => exact inf_le_inf hh.sub ih

def tally (N t a : ℕ) (S S' : B → Finset T) :
    {n : ℕ} → Layers B T K m s n → Layers B T K m s n → ℕ
  | _, .nil,.nil => 0
  | _, .cons h x,.cons i y => Shelf.tally N t a S S' h i + tally N t a S S' x y

omit [Fintype T] in
theorem tally_self (N t a : ℕ) (S : B → Finset T) (x : Layers B T K m s n) :
    tally N t a S S x x = 0 := by
  induction x with
  | nil => rfl
  | cons _ _ ih => rw [tally,ih,Shelf.tally_zero,Nat.zero_add]

omit [Fintype T] in
theorem tally_join (N t a : ℕ) (hxy : Grows x y) (hyz : Grows y z)
    (hs : ∀ i, S i ⊆ S' i) (hs' : ∀ i, S' i ⊆ S'' i) :
    tally N t a S S' x y + tally N t a S' S'' y z = tally N t a S S'' x z := by
  induction hxy with
  | nil => cases z; rfl
  | cons hh _ ih =>
    cases hyz with
    | cons kk kh =>
      have hu := Shelf.tally_join N t a hh kk hs hs'
      have hv := ih kh
      rw [tally,tally,tally]
      omega

theorem tally_le (hn : Fintype.card T ≤ N) (hm : m*2 ≤ N) :
    tally N t a S S' x y ≤ n * (Fintype.card B * Bank.cap N s t (a*2) 4) := by
  induction x with
  | nil => cases y; simp [tally]
  | cons h x ih =>
    cases y with
    | cons i y =>
      rw [tally,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (Shelf.tally_le hn hm)

end Layers
end Rank2.Large
