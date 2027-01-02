import NR15.Root.PileTrim

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X p r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

abbrev Desk (F : Type) := ((Port.Factors F × Stack) × ℕ) × Mem Bool × Mem ℕ × Mem ℕ
def desk (D : Port.Factors F) (s₀ : Stack) (m : ℕ) (paint : Mem Bool) (own values : Mem ℕ) :
    Desk F := (((D,s₀),m),paint,own,values)

structure Office (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ)
    (χ : I → Bool) (W S : Finset I) (v : Desk F) : Prop where
  visible : Vault.Visible v.1.1.1 ι K W
  grade : Graded K χ Bool.not
  bij : Set.InjOn ι W
  color : Vault.Paint ι χ W v.2.1
  names : Vault.Names ι h S v.2.2.1
  rank : ∀ i ∈ S, v.2.2.2 (ι i) = ρ i
  room : Vault.Scope ι W v.1.2
  large : W.card < v.1.2

def Work (ε : ℝ) (X r q : ℕ) : Prop :=
  (r+1 ≤ X) ∧ q ≤ X ∧ ∀ m t, m ≤ r+1 → Vault.sampling ε m q t ≤ (X:ℝ)*t

structure Capacity (ε : ℝ) (X r : ℕ) (v : Desk F) : Prop where
  cheap : Work ε X r (Port.width v.1.1.1)
  lot : v.1.1.2.1 ≤ r

def tariff (m X n p : ℕ) := 128 * TF.scale m * (X*n + m*p)
def bid (m X : ℕ) (χ : I → Bool) (S : Finset I) :=
  tariff m X S.card (Spine.dark χ S).card

theorem scale_one (m : ℕ) : 1 ≤ TF.scale m := by
  have := Partition.log_positive m
  unfold TF.scale; exact Nat.mul_pos (by decide) (pow_pos this _)

theorem scale_log (p : n ≤ m) : logFactor n ≤ TF.scale m := by
  have l := logFactor_mono (p.trans (Nat.le_succ m))
  exact l.trans ((Nat.le_self_pow (show 6 ≠ 0 by decide) _).trans
    (Nat.le_mul_of_pos_left _ (by decide)))

theorem tariff_split {T : Finset I} (u : T ⊆ S) :
    bid m X χ T + bid m X χ (S \ T) = bid m X χ S := by
  have a : dark χ (S \ T) = dark χ S \ dark χ T := by
    ext; simp only [Spine.dark,mem_filter,mem_sdiff];tauto
  have b : dark χ T ⊆ dark χ S := filter_subset_filter _ u
  unfold bid tariff
  rw [a,←Nat.mul_add,add_add_add_comm,←Nat.mul_add,←Nat.mul_add,
    card_sdiff_of_subset u,card_sdiff_of_subset b,
    Nat.add_sub_of_le (card_le_card u),Nat.add_sub_of_le (card_le_card b)]

end NR15.Root.Cargo
