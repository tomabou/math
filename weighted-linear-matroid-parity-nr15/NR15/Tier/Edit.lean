import NR15.Tier.Alter
/-! Sparse application of the component's change of coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew Matrix Finset NR53.Front NR15.Tier.Stream
open NR53.Phys.Bands NR53.Phys.Bands.Level
open NR15.Tier.Wire.Reader (run Computed Shelved exposed)
open SignedTerminal
variable {F : Type} [Field F] [DecidableEq F] (x : Hand F) (y : Output)

def every (n : ℕ) : Ids := (n,tab 0 n id)
def localMap (x : Hand F) :=
  rectangle (changed x) (2*pairs x+1) fun i k =>
    Q x (target x (atSlot x i)-1) (axisAt x (k-1))
def edit := Trim.run (localMap x) (changed x) (every y.1,pack x y,colors x y)
def edited (i k : ℕ) :=
  if altered x k then edit x y (keySlot x k) i else pack x y i (k+1)
abbrev spot (x : Hand F) (k : Axis x) := (number x k).val+1

variable {x y} {Z : Chart.Form F (pairs x)}
theorem Profile.edit_sum (p : Profile x Z y) (i : Fin y.1) {a : ℕ} (h : a < changed x) :
    edit x y a i.val =
      ∑ k : Axis x, localMap x a (spot x k) * pack x y i.val (spot x k) := by
  have e : (every y.1).2 i.val = i.val := tab_in _ _ i.isLt
  have u := p.shape.run_eq (localMap x) h (J:=every y.1) (show i.val < _ from i.isLt)
    (e.trans_lt i.isLt)
  rw [e] at u
  exact u.trans (Fintype.sum_equiv (face x) _ _ (fun _ => rfl))

namespace Site
variable {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n} {f : Axis x ↪ Fin n}
  {C Y : Matrix (Fin n) (Fin n) F} {u W : Fin n → Fin n → F}
  (h : Site x X ρ j f) (b : Computed X ρ C u Y W)
include h b

theorem exposed_at (i k : Axis x) :
    exposed (map x) (Q x) (axisAt x (number x i).val) (axisAt x (number x k).val) =
      W (f i) (f k) := by
  rw [h.address,h.address,h.view.view]
  exact b.visible _ _

theorem edited_sum (p : Profile x Z y) (i : Fin y.1) (k : Axis x) :
    edited x y i.val (number x k).val =
      ∑ l : Axis x, W (f l) (f k) * pack x y i.val (spot x l) := by
  rw [edited]
  by_cases a : map x (axisAt x (number x k).val) ≠ 0
  · have e : altered x (number x k).val = true := decide_eq_true a
    obtain ⟨t,v⟩ := (numbered_changes x).upper _ (number x k).isLt e
    rw [ite_eq_left e,p.edit_sum i t]
    refine sum_congr rfl fun l _ => congrArg (· * _) ?_
    rw [localMap,rectangle_in _ t (Nat.succ_lt_succ ((number x l).isLt)),← h.exposed_at b]
    change atSlot x (keySlot x (number x k).val) = (number x k).val at v
    rw [v,target,Nat.succ_sub_one,Wire.Reader.exposed,ite_eq_right a]
  have e : altered x (number x k).val ≠ true := mt of_decide_eq_true a
  rw [ite_eq_right e,sum_eq_single k]
  · rw [← h.exposed_at b,Wire.Reader.exposed,ite_eq_left (not_ne_iff.mp a),ite_eq_left rfl,one_mul]
  · intro l _ v
    rw [← h.exposed_at b,Wire.Reader.exposed,ite_eq_left (not_ne_iff.mp a),h.address,h.address,
      ite_eq_right (fun t => v (f.injective (Fin.ext t))),zero_mul]
  simp

theorem edit_real (p : Profile x (Y.submatrix f f) y)
    {T : Selection (pairs x) → Option (Axis x) → F}
    (l : ∀ V, Response F (check x (Y.submatrix f f) (column x) V) (T V))
    (i : Fin y.1) :
    ∃ c : F, c ≠ 0 ∧ ∀ k : Axis x, edited x y i.val (number x k).val =
      c * decode f W (T (labels (pairs x) y i)) (f k) := by
  obtain ⟨c,t,e⟩ := p.realize l i
  refine ⟨c,t,fun k => ?_⟩
  rw [h.edited_sum b p,decode_expansion,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [spot,e];ring

end Site
end NR15.Tier.Deal
