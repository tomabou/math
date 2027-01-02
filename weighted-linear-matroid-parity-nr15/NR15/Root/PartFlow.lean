import NR15.Root.PartHeight

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable {P : ℕ} {x w z : Cursor F} {b B₀ : Blocks} {d r : ℕ}
local notation "sz" => Fintype.card I

def level (n : ℕ) := Nat.log 2 n

theorem decrease (m : S.Nonempty) (t : 2*S.card ≤ sz) (v : U ⊆ S) :
    level U.card + 1 ≤ level sz := by
  have x := card_pos.mpr m
  have y := Nat.log_mono_right (b:=2) (by omega : S.card * 2 ≤ sz)
  rw [Nat.log_mul_base (by decide) x.ne'] at y
  exact (Nat.add_le_add_right (Nat.log_mono_right (card_le_card v)) _).trans y

theorem grant_child (m : S.Nonempty) (t : 2*S.card ≤ sz) (v : U ⊆ S) (P : ℕ) :
    scale P (R (here U χ)) (Fintype.card U) (level (Fintype.card U)) ≤
      letter P * R χ * S.card * level sz := by
  have w : R (here U χ) ≤ R χ := by
    rw [R,R,dark_cast]
    exact Nat.succ_le_succ (card_le_card (dark_le χ (subset_univ _)))
  rw [Fintype.card_coe,scale]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ w)
    (max_le (card_le_card v) (card_pos.mpr m))) (decrease m t v)

def Back (x w : Cursor F) (n : ℕ) :=
  ∀ y m, Nest.Work (engine F) w y m → Nest.Work (engine F) x y (n+m)

theorem Back.refl (x : Cursor F) : Back x x 0 := fun _ _ b => by simpa
theorem Back.extend (v : Back x w n) (u : Back w z m) : Back x z (n+m) := by
  intro y k h
  rw [Nat.add_assoc]
  exact v y _ (u y k h)

def Solves (P : ℕ) (K : Matrix I I F) (h : I → I) (e : I → ℕ) (χ : I → Bool)
    (p : I → ℤ) (v : Seed F) :=
  ∃ x A L n m, (initial F).Runs v x n ∧ Nest.Work (engine F) x A m ∧
    Listed K h e χ p (Fintype.card I / 2) univ L ∅ A ∧
    n + m ≤ scale P (R χ) (Fintype.card I) (level (Fintype.card I))

def Children (P : ℕ) {K : Matrix I I F} {h : I → I} (a : Stars K h)
    (e : I → ℕ) (χ : I → Bool) (p : I → ℤ) (v : Seed F) :=
  ∀ U, ∀ o : AllOrNone h U, 2 * U.card ≤ Fintype.card I → ∀ l : Stack, l.Lists (U.image e) →
    Solves P (within U K) (owner o a.idem) (here U e) (here U χ) (here U p) (slide v l)

def atBlock (v : Seed F) (b : Blocks) (k : ℕ) (q : Mem Bool) (A : Inventory F) :
    Cursor F := ((header v b,k),q,A)

def transfer (P : ℕ) (K : Matrix I I F) (h : I → I) (e : I → ℕ) (χ : I → Bool)
    (p : I → ℤ) (v : Seed F) (b : Blocks) (n : ℕ) (A : Inventory F)
    (q : Mem Bool) (T S : Finset I) :=
  ∃ L C, Listed K h e χ p (Fintype.card I / 2) univ L (T \ S) C ∧
    Back (atBlock v b n q A) (atBlock v b (n+1) (remove (b.2 n).2 q)
      C) (grant P χ (level (Fintype.card I)) S)

end NR15.Root.Partition
