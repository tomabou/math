import Rank2.Extension.Load
import Rank2.Stage

/-! Construct all natural residues in binary using only zero, one and
addition, then decide whether the characteristic needs a special branch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {w : ℕ} {k : Kernels I}
  {A B C : Wire}
open Matrix Code

variable {d j n : ℕ} {g : Gauge K}

def digit (n : ℕ) : Code Scalar Scalar :=
  .add (.add .arg .arg) (.lit (decide (n % 2 = 1)))

def binary : ℕ → ℕ → Code A Scalar
  | 0, _ => .lit false
  | j+1,n => (binary j (n/2)).seq (digit n)

def logarithm (d : ℕ) := Nat.log 2 d + 1

def alphabet (d : ℕ) : Code A (Point d) := .tab fun i => binary (logarithm d) i.val

theorem binary_computes (x : A K) (g : Gauge K) (hn : n < 2^j) :
    Computes g (binary j n) x (n : K) (1+3*j) 1 (2*j) := by
  induction j generalizing n with
  | zero =>
    have hz : n = 0 := by simpa using hn
    rw [binary,hz,Nat.cast_zero]
    exact Computes.zero g x one_ne_zero (ValidScale.one _)
  | succ j ih =>
    rw [binary]
    have hh := ih (n := n/2) (by rw [pow_succ] at hn; omega)
    have harg : Computes g (.arg : Code Scalar Scalar) ((n/2 : ℕ) : K) ((n/2:ℕ):K)
        0 1 (2*j) := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hh.2⟩
    have hb : Computes g (.lit (decide (n%2=1)) : Code Scalar _) ((n/2:ℕ):K)
        ((n%2:ℕ):K) 1 1 (2*j+1) := by
      rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with he|he
      · rw [he,Nat.cast_zero]
        exact Computes.zero g _ one_ne_zero (ValidScale.one _)
      · rw [he,Nat.cast_one]
        exact Computes.one g _ one_ne_zero (ValidScale.one _)
    have hd := (harg.add harg).add hb
    have he : ((n/2:ℕ):K) + ((n/2:ℕ):K) + ((n%2:ℕ):K) = (n:K) := by
      rw [← Nat.cast_add,← Nat.cast_add,show n/2 + n/2 + n%2 = n by omega]
    rw [he] at hd
    rw [show 2*(j+1) = 2*j+1+1 by omega]
    exact ⟨(seq_meets hh.1 hd.1).weaken (by omega) (by omega),hd.2⟩

theorem logarithm_pos (d : ℕ) : 0 < logarithm d := Nat.succ_pos _
theorem logarithm_bound (d : ℕ) : logarithm d ≤ d+1 :=
  Nat.add_le_add_right (Nat.log_le_self 2 d) _

def alphaW (d : ℕ) := d*(1+3*logarithm d + 2)
def alphaH (d : ℕ) := 2*logarithm d+2

theorem alphabet_meets (x : A K) (g : Gauge K) (d : ℕ) :
    Meets ((alphabet d).run (height g) x) (residues d K) (alphaW d) (alphaH d) ∧
    Stage.Bounded g (alphaH d) (residues d K) := by
  have h (i : Fin d) : Computes g (binary (logarithm d) i.val) x (residues d K i)
      (1+3*logarithm d) 1 (2*logarithm d) :=
    binary_computes x g (i.isLt.trans (Nat.lt_pow_succ_log_self (by decide) d))
  refine ⟨?_,fun i => (h i).2.height_le⟩
  unfold alphaW
  have ha := Code.tab_meets (fun i => (h i).1)
  rw [Fintype.card_fin] at ha
  exact ha

def Large (K : Type) [Field K] (d : ℕ) :=
  ∀ j : Fin d, j.val.Prime → residues d K j ≠ 0

omit [DecidableEq K] in
theorem large_iff : Large K d ↔ Function.Injective (residues d K) := by
  constructor
  · intro h i j he
    apply Fin.ext
    have hc : CharP K (ringChar K) := inferInstance
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp|hp
    · have hl : d ≤ ringChar K := le_of_not_gt fun hl =>
        h ⟨_,hl⟩ hp (CharP.cast_eq_zero K (ringChar K))
      exact CharP.natCast_injOn_Iio K (ringChar K) (i.isLt.trans_le hl) (j.isLt.trans_le hl) he
    · rw [hp] at hc
      let _ := CharP.charP_to_charZero K
      exact Nat.cast_injective (R := K) he
  · intro hin j hj hz
    have h := hin (a₁ := j) (a₂ := ⟨0, j.isLt.trans' hj.pos⟩) (by simpa [residues] using hz)
    exact hj.ne_zero (congrArg Fin.val h)

omit [DecidableEq K] in
theorem large_gauge (f : Rating K) : Large K d := by
  letI : CharZero K := f.char
  intro j hj h
  simp [residues,hj.ne_zero] at h

end Rank2.Extension
