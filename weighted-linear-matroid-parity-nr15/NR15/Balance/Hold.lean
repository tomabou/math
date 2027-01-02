import NR15.Balance.Archive

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}


namespace Alight
def credit (Q : ℕ) (b : Board) (D : Factors F) (i : ℕ) :=
  countAt b (tip b D i) (ink b i) + (2*Q+1)
def bank (Q : ℕ) (b : Board) (D : Factors F) :=
  ∑ i ∈ sites b, credit Q b D i
def face (N Q : ℕ) (b : Board) (i : ℕ) :=
  4*Q + if ink b i then N else 0
def worth (N Q : ℕ) (b : Board) (S : Finset ℕ) :=
  S.card * (4*Q) + (dark S (ink b)).card * N

theorem credit_le (v : Fit N Q b) (q : 0 < Q) (D : Factors F) (i : ℕ) :
    credit Q b D i ≤ face N Q b i := by
  have t := (count_bound b (tip b D i) (ink b i)).trans
    ((seq_count ..).le.trans (v.count (ink b i)))
  unfold credit face;cases z : ink b i <;> rw [z] at t <;> simp [spanAt] at t ⊢ <;> omega

theorem cost_of_set (N Q : ℕ) (b : Board) (S : Finset ℕ) :
    ∑ i ∈ S, face N Q b i = worth N Q b S := by
  unfold face worth dark
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul]

theorem sites_le (v : Fit N Q b) : (sites b).card ≤ N :=
  (card_le_card (show sites b ⊆ range N from fun _ y =>
    mem_range.mpr ((in_sites y).trans_le v.bound))).trans (card_range _).le

theorem bank_le (v : Fit N Q b) (q : 0 < Q) (a₀ : (blackSites b).card ≤ Q) :
    bank Q b D ≤ 5*N*Q := by
  refine le_trans (sum_le_sum (s:=sites b) fun i _ => credit_le v q D i) ?_
  rw [cost_of_set,worth]
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ (sites_le v))
    (Nat.mul_le_mul_right _ a₀)).trans ?_
  exact le_of_eq (by ring)

theorem count_sub (x₁ : rows c ⊆ rows b) (e : ∀ i ∈ rows c, hue c i = hue b i) :
    countAt c i β ≤ countAt b i β := by
  refine card_le_card ?_
  intro j s₀
  obtain ⟨g,l,u⟩ := section_iff.mp s₀
  exact section_iff.mpr ⟨x₁ g,l,u.imp_right (fun h => (e _ g).symm.trans h)⟩

theorem Firm.keep_chief (z : Firm c D') (q : Settled c D' mask)
    (v : i ∈ cols (keep c mask)) : chief (keep c mask) i = chief c i := by
  have y := q.tr v
  have l := (origin c).mem _ y
  have r := (z.alias y).2.mpr (q.row_iff.mp (Gate.sub _ v))
  have w₁ : chief c i ∈ cols (keep c mask) :=
    col.mpr ⟨q.row_iff.mpr r,(col.mp l).2⟩
  have m := (origin (keep c mask)).mem _ v
  have a₁ := (chief_eq (q.tr m) y).mpr (chief_family v)
  have a₂ := (chief_eq w₁ v).mpr (chief_family y)
  exact le_antisymm (a₂ ▸ (origin _).low _ w₁) (a₁ ▸ (origin _).low _ (q.tr m))

theorem Firm.remaining (z : Firm c D') (q : Settled c D' mask) :
    sites (keep c mask) = (sites c).filter fun j => 0 < tip c D' j := by
  ext i
  constructor
  · intro v
    have m := sites_col v
    have y := q.tr m
    exact mem_filter.mpr ⟨(origin c).leaders_iff.mpr
      ⟨y,(z.keep_chief q m).symm.trans (chief_spec v)⟩,
      (tip_iff y).mpr (q.row_iff.mp (Gate.sub _ m))⟩
  intro y
  obtain ⟨m,v⟩ := mem_filter.mp y
  have a₀ := sites_col m
  have h₁ : i ∈ cols (keep c mask) :=
    col.mpr ⟨q.row_iff.mpr ((tip_iff a₀).mp v),(col.mp a₀).2⟩
  exact (origin _).leaders_iff.mpr ⟨h₁,(z.keep_chief q h₁).trans (chief_spec m)⟩

end Alight


end NR15.Gate
