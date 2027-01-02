import NR15.Root.PartCollect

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

theorem isZero (u : Made K h e χ T b) (d : Fintype.card I = 0) : b = Spine.blank := by
  cases u with
  | start => rfl
  | next _ w => have j := (card_pos.mpr w.ne).trans_le (card_le_univ _); omega
theorem solves (s : Stored K h e χ v) (a : Stars K h) (g : Graded K χ Bool.not)
    (pr : Graded K p Neg.neg) (lim : sz ≤ P) :
    Solves P K h e χ p v := by

  generalize d₀ : Fintype.card I = d
  induction d using Nat.strong_induction_on generalizing I v with
  | h d ih =>
    by_cases sd : d = 0
    · obtain ⟨b,u,t⟩ := init_ready s g a
      obtain rfl := isZero u (d₀.trans sd)
      ·
        have end₀ : univ = (∅ : Finset I) := card_eq_zero.mp (by rw [card_univ,d₀,sd])
        refine ⟨_,empty F,[],_,1,t,.halt rfl ⟨rfl,by decide⟩,
          ⟨by rw [end₀]; exact .nil _,⟨rfl,by simp⟩,by simp [Toned],by simp [Strict]⟩,?_⟩
        exact le_trans (Nat.add_le_add_left (Nat.le_add_left ..) _) (grant_full lim χ _)
    apply completed s a g pr _ lim
    intro U o b l y
    have d' : U.card < d := by omega
    exact ih U.card d' (slid s a o y) (a.restrict o) (g.sub _)
      (pr.sub _) (by rw [Fintype.card_coe]; omega) (Fintype.card_coe _)

def limit (n : ℕ) := 20000000*(n+3)^5

theorem safe : scale sz (R χ) sz (level sz) ≤ limit sz := by
  have b : R χ ≤ sz + 3 :=
    (Nat.add_le_add_right (card_le_univ _) _).trans (by omega)
  have h : level sz+1 ≤ sz+3 := by
    have t := Nat.log_le_self 2 (Fintype.card I)
    unfold level
    omega
  have u : logFactor (sz+1) ≤ sz+3 := Nat.log_le_self ..
  unfold scale letter
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u 2)) b)
      (max_le (by omega) (by omega) : max sz 1 ≤ sz+3)) h) ?_
  unfold limit
  exact le_of_eq (by ring)

end NR15.Root.Partition
