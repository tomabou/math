import NR15.Census.Limits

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

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
open Panel
namespace Census
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}
variable {b₁ : Board} {D₀ : Factors F} {j₀ : ℕ}
variable {a₀₀ : Meter} {rep : Horizon.Report F} {ζ ρ μ ν : ℕ}
variable {d₁ : Split} {w₀₀ : Mem ℕ}
variable {h₁ : Horizon.Frame u b c D D' t a₀₀}

variable {z : Profile}

theorem interval (l₀ : lo ≤ hi) (v : ∀ i ∈ S, lo ≤ i ∧ i < hi ∧ n ≤ partCost z i) :
    mass z lo + S.card * n ≤ mass z hi := by
  have h : Disjoint (range lo) S :=
    disjoint_left.mpr fun i r t => (mem_range.mp r).not_ge (v i t).1
  have d : S.card * n ≤ ∑ i ∈ S, partCost z i := by
    simpa using (sum_le_sum (s:=S) (f:=fun _ => n) fun i w => (v i w).2.2)
  refine (Nat.add_le_add_left d _).trans ?_
  unfold mass
  rw [← sum_union h]
  refine sum_le_sum_of_subset ?_
  exact union_subset (range_mono l₀) (fun _ y => mem_range.mpr (v _ y).2.1)

theorem group 
    (v : ∀ i ∈ S, i < extent z.1.2 ∧ cut z j ≤ i ∧ i < cut z (j+1) ∧ n ≤ partCost z i)
    (y : weight z ≤ scale z.1.1 * m * n) : S.card ≤ m := by
  by_contra! h
  have ne : S.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt h)
  let k := S.max' ne
  have t₁ := v k (max'_mem ..)
  have t₂ := t₁.2.1
  have b₁ : j * weight z ≤ scale z.1.1 * mass z (cut z j) :=
    le_of_not_gt fun e => (lt_irrefl _)
      ((passed (t₂.trans_lt t₁.1) (le_max_left ..)).mpr e)
  have b₂ := (passed t₁.1 ((le_max_left ..).trans t₂)).mp t₁.2.2.1
  have a : mass z (cut z j) + (S.erase k).card*n ≤ mass z k := by
    apply interval t₂
    intro i m
    obtain ⟨p,t⟩ := mem_erase.mp m
    exact ⟨(v i t).2.1,lt_of_le_of_ne (le_max' S i t) p,(v i t).2.2.2⟩
  have a₁ : m ≤ (S.erase k).card := by
    rw [card_erase_of_mem (max'_mem ..)];omega
  have a₂ := Nat.mul_le_mul_left (scale z.1.1) a
  rw [mul_add,← mul_assoc _ _ n] at a₂
  have a₃ := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (scale z.1.1) a₁)
  rw [add_mul,one_mul] at b₂
  omega

end Census
end NR15.Gate
