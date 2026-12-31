import Rank2.UniformExtension.Symbols
import Rank2.Extension.Residues

/-! Starting at size 2, square until the target alphabet fits.
No loop counter is chosen by nonconstructive minimization. -/
set_option autoImplicit false
namespace Rank2.UniformExtension

variable {p d k : ℕ}

def sizeLoop (d : ℕ) : ℕ → ℕ → ℕ → Meter ℕ
  | 0,k,_ => ⟨k,4⟩
  | fuel+1,k,s =>
    if d ≤ s then ⟨k,8⟩ else
      let r := sizeLoop d fuel (k+1) (s*s)
      ⟨r.val,r.work+20⟩

def stages (d : ℕ) : Meter ℕ := sizeLoop d d 0 2

theorem size_work (d fuel k s : ℕ) : (sizeLoop d fuel k s).work ≤ 8+20*fuel := by
  induction fuel generalizing k s with
  | zero => exact (by decide : 4 ≤ 8)
  | succ j ih =>
    rw [sizeLoop]
    split
    · dsimp only; omega
    have h := ih (k+1) (s*s)
    dsimp only
    omega

def Fits (d k : ℕ) :=
  d ≤ 2^degree k ∧ degree k ≤ 2*Extension.logarithm d

theorem size_ok (fuel : ℕ) (hk : degree k ≤ 2*Extension.logarithm d) (hf : d ≤ k+fuel) :
    Fits d (sizeLoop d fuel k (2^degree k)).val := by
  induction fuel generalizing k with
  | zero =>
    refine ⟨?_,hk⟩
    rw [sizeLoop]
    dsimp only
    have h := degree_ge k
    have hu := Nat.lt_two_pow_self (n:=degree k)
    omega
  | succ i ih =>
    rw [sizeLoop]
    split
    · next h => exact ⟨h,hk⟩
    next h =>
    have ht : degree k ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by decide) (by omega)
    have hr := ih (k:=k+1)
      (by rw [degree,Extension.logarithm]; omega) (by omega)
    rw [show 2^degree (k+1) = 2^degree k * 2^degree k by
      rw [degree,mul_two,pow_add]] at hr
    exact hr

theorem stages_ok (d : ℕ) : Fits d (stages d).val :=
  size_ok d (k:=0) (by rw [degree,Extension.logarithm]; omega) (by omega)

theorem stages_work (d : ℕ) : (stages d).work ≤ 8+20*d := size_work ..

abbrev width (d : ℕ) := degree (stages d).val

def built (p d : ℕ) [NeZero p] : Meter (Fin d → Sq (width d) ℕ) :=
  let r := stages d
  let q := matrices p d r.val
  ⟨q.val,r.work+q.work+16⟩

def construction (d : ℕ) := 20000*(d+1)*Extension.logarithm d^3

theorem built_bound [NeZero p] (hp : p ≤ d) : (built p d).work ≤ construction d := by
  have ht := stages_work d
  have ha := (stages_ok d).2
  have hh := (output_bound hp (stages d).val).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
  unfold built construction
  dsimp only
  refine (Nat.add_le_add_right (Nat.add_le_add ht hh) _).trans ?_
  unfold Extension.logarithm
  ring_nf
  omega

theorem built_symbols [Fact p.Prime] (d : ℕ) :
    Extension.SymbolTable p d (width d) (built p d).val :=
  output_symbols (stages_ok d).1

end Rank2.UniformExtension
