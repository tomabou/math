import NR15.Cedar.Canon
import NR15.Tier.WqSort
import NR15.Cedar.Path
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {h : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}
variable {a₀ a₁ : Entry F} {q q' : List (Entry F)}
open NR15.Vote


def proxy (x : Tableau F) (f : Replace.Packet F) : Refill.File F :=
  (((0,x,f),fun _ _ _ => 0),fun _ => 0)

def replica (n : ℕ) (π : Fin n → ℤ) (f : Replace.Packet F) :=
  proxy ((n,fun _ => false,fun _ _ => 0),fun j => if g : j < n then π ⟨j,g⟩ else 0) f

def Wins (x : Refill.File F) (n k : ℕ) :=
  ∀ j : Fin n, (x.flags k).1 = j.val → ∀ i : Fin n, Selected x n k i →
    x.price n k i = x.price n k j → x.vectors k i.val ≠ 0 → Vote.High x k i j

def Initial (x : Refill.File F) (n : ℕ) (I : Set ℕ) :=
  (∀ k ∈ I, k < x.count) ∧
  (∀ k ∈ I, ∀ l < k, ∀ i : Fin n, Selected x n k i → Selected x n l i → l ∈ I) ∧
  ∀ k ∈ I, Wins x n k ∧ Narrow x n k


end NR15.Cedar
