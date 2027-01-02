import NR15.Laurel.Law

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

abbrev orig (n : ℕ) (x : Refill.File F) := Replace.rows (Refill.tag x n).packet
abbrev gate (n : ℕ) (x : Refill.File F) (b : ℕ) :=
  Replace.chip (Replace.oldRule (Refill.tag x n).packet.2.1 b (orig n x b))

theorem entry (d : b < x.count) (i : Fin n) : orig n x b i.val = x.vectors b i.val :=
  rectangle_in _ d i.isLt

theorem appeal (d : b < x.count) (i : Fin n) :
    (Refill.tag x n).past b i = (Refill.tag x n).product b (orig n x b) i.val := by
  have h := (Replace.output_ok true (Refill.tag x n).packet b d).2
  exact congrFun h i.val

theorem action (d : b < x.count) (i : Fin n) :
    gate n x b v i.val = v i.val + v (x.flags b).1 *
      (x.vectors b i.val - Replace.unit F (x.flags b).1 i.val) := by
  rw [Replace.chip_at]
  change v _ + v (x.flags b).1 * (tab (0 : F) n (fun j =>
    orig n x b j - Replace.unit F (x.flags b).1 j) i.val) = _
  rw [tab_in _ _ i.isLt,entry d]

theorem redress (h : b < σ.arg.1.1) (v : Mem F) (i : Fin n) :
    σ.inverseAt (b+1) v i.val =
    σ.inverseAt b v i.val + σ.inverseAt b v (σ.address b) * (σ.result.1.1 b).2 i.val := by
  rw [Session.address, (σ.done.1 b h).1]
  simp only [Session.inverseAt,Replace.seq,Replace.advance,Bool.false_eq_true,↓reduceIte,
    LinearMap.comp_apply]
  rfl

def Fits (Z : Set (Fin n)) (v : Mem F) :=
  Replace.Pad n v ∧ ∀ i : Fin n, i ∉ Z → v i.val = 0

theorem proper (d : k < x.count) (h : Law n x k) : Fits (arm n x k) (orig n x k) := by
  constructor
  · intro j w
    change rectangle x.count n x.vectors k j = 0
    simp [rectangle,tab,d,Nat.not_lt.mpr w]
  intro i w
  rw [entry d,h.off _ w]

theorem carry (h : Replace.Pad n v) : Replace.Pad n (gate n x b v) := by
  intro j w
  rw [Replace.chip_at]
  change v j + v _ * (tab (0 : F) n (fun j =>
    orig n x b j - Replace.unit F (x.flags b).1 j) j) = _
  simp [tab,Nat.not_lt.mpr w,h j w]


end NR15.Laurel
