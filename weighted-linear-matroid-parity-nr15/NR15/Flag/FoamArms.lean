import NR15.Flag.WharfPay
import NR15.Flag.MixCanopy
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Foam
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Root.DNS Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x} {q : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {ξ : Mem ℕ}
    {D : Finset (Fin N)} {A : Ids} {d : Bool}
    {ι : Type} {T : ι → ℝ}

open Wharf Bottom
def take (v : Wharf.Input F) :=
  if v.2 = center v.1.2 then 0 else sizeOfCard v.1.1 v.2
def label (v : Wharf.Input F × ℕ) :=
  Mix.tag (arm v.1.1 v.1.2 v.2) (Bundle.black (prior v.1.1.1 v.1.2) v.2)
def index (u : Wharf.Form F) := roster u.1
def members (u : Wharf.Form F) :=
  (Flatten.table index take (fun _ => false) label (fun _ => false) u).1

def side (u : Wharf.Form F) := Mix.classify (members u)
def amount (u : Wharf.Form F) :=
  ∑ i ∈ range (index u).1, (take (Flatten.key index u i) + 1)

variable {u : Wharf.Form F}
theorem amount_eq (u : Wharf.Form F) :
    amount u = (members u).1 + (index u).1 := by
  rw [amount,members,Flatten.table,Flatten.size_built,sum_add_distrib]
  simp only [sum_const,card_range,smul_eq_mul,mul_one]

theorem mem_side :
    Mix.member (side u) d j ↔ ∃ i ∈ Tile.names (index u), i ≠ center u.2 ∧
      ∃ k < sizeOfCard u.1 i,
      (d = false ∨ Bundle.black (prior u.1 i) k = true) ∧ arm u i k = j := by
  rw [side,Mix.classify_member]
  constructor
  · rintro ⟨a,h,e⟩
    obtain ⟨i,v,k,m,rfl⟩ := Flatten.mem_table.mp h
    change k < if i = center u.2 then 0 else sizeOfCard u.1 i at m
    split at m
    · omega
    next r => exact ⟨i,v,r,k,m,(Mix.decode _).mp e⟩
  rintro ⟨i,v,e,k,h,r⟩
  have z : k < take (u,i) := by simp [take,e,h]
  exact ⟨label ((u,i),k),Flatten.mem_table.mpr ⟨i,v,k,z,rfl⟩,(Mix.decode _).mpr r⟩

theorem amount_le (u : Wharf.Form F) :
    amount u ≤ Deck.length (cargo u) := by
  refine le_trans ?_ (Wharf.cheap u)
  apply sum_le_sum
  intro i _
  exact Nat.succ_le_succ (show take (Flatten.key index u i) ≤ setup (u,i) by
    unfold take
    split
    · exact Nat.zero_le _
    exact le_rfl)

end NR15.Flag.Aux.Foam
