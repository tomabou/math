import Rank2.OnlineBool.Field

/-! An inverse table made by enumerating the p candidates for each
residue. Entries of the table are small integers. No field inversion
is used in constructing the table. -/
set_option autoImplicit false
namespace Rank2.OnlineBool
variable {p : ℕ} [Fact p.Prime]

def inverse (x : ZMod p) : ℕ → Run (ZMod p)
  | 0 => .step 0 4
  | j+1 =>
    let t := inverse x j
    .step (if x*(j:ZMod p) = 1 then (j:ZMod p) else t.val) (t.work+16)

theorem inverse_cost (x : ZMod p) (k : ℕ) : (inverse x k).work = 4+16*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [inverse,Run.step,ih,Nat.mul_succ,Nat.add_assoc]

theorem inverse_done (x : ZMod p) (k : ℕ) (hx : x = 0 ∨ (x⁻¹).val < k) :
    (inverse x k).val = x⁻¹ := by
  induction k with
  | zero =>
    have he : x = 0 := hx.resolve_right (by omega)
    simp [inverse,Run.step,he]
  | succ j ih =>
    rw [inverse]
    simp only [Run.step]
    split
    · exact (inv_eq_of_mul_eq_one_right (by assumption)).symm
    · apply ih
      rcases hx with rfl | hl
      · exact Or.inl rfl
      by_cases hn : x = 0
      · exact Or.inl hn
      right
      by_contra h
      have he : j = (x⁻¹).val := by omega
      subst j
      exact absurd (by rw [ZMod.natCast_zmod_val,mul_inv_cancel₀ hn] :
        x*(((x⁻¹).val:ℕ):ZMod p) = 1) (by assumption)

theorem inverse_full (x : ZMod p) : (inverse x p).val = x⁻¹ :=
  inverse_done x p (.inr (ZMod.val_lt _))


def fill (p : ℕ) [Fact p.Prime] : ℕ → Run (Array (ZMod p))
  | 0 => .step (Array.mkEmpty p) (p+4)
  | j+1 =>
    let t := fill p j
    let u := inverse (j : ZMod p) p
    .step (t.val.push u.val) (t.work+u.work+8)

theorem fill_ok (k : ℕ) :
    (fill p k).val = Array.ofFn (fun i : Fin k => (i.val : ZMod p)⁻¹) := by
  induction k with
  | zero => simp [fill,Run.step]
  | succ j ih =>
    rw [fill,Array.ofFn_succ]
    simp only [Run.step,ih,inverse_full,Fin.val_castSucc]

theorem fill_cost (k : ℕ) :
    (fill p k).work = p+4+(12+16*p)*k := by
  induction k with
  | zero => simp [fill,Run.step]
  | succ j ih =>
    simp only [fill,Run.step,inverse_cost,ih,Nat.mul_succ]
    omega

def read (xs : Array (ZMod p)) (x : ZMod p) : ZMod p :=
  xs[x.val]?.getD 0

theorem read_ok :
    read (fill p p).val = (fun x : ZMod p => x⁻¹) := by
  funext x
  rw [read,fill_ok,Array.getElem?_eq_getElem (by simpa using ZMod.val_lt x)]
  simp

def field (p : ℕ) [Fact p.Prime] : Run (Field (ZMod p)) :=
  let t := fill p p
  let f := read t.val
  .step (shortcut f (fun x y => x * f y) read_ok (by
    funext x y
    exact (congrArg (x * ·) (congrFun read_ok y)).trans (div_eq_mul_inv _ _).symm))
    (t.work+16)

theorem field_ok : (field p).val = (inferInstance : Field (ZMod p)) :=
  shortcut_eq _ _ read_ok (by
    funext x y
    exact (congrArg (x * ·) (congrFun read_ok y)).trans (div_eq_mul_inv _ _).symm)

theorem field_cost : (field p).work ≤ 64*p^2 := by
  have hp := (Fact.out (p:=p.Prime)).two_le
  simp only [field,Run.step,fill_cost]
  nlinarith

end Rank2.OnlineBool

