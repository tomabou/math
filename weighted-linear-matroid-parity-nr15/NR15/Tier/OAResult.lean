import NR15.Tier.OASwept
/-! M1 plus the saturated service solves the unrestricted problem,
with the same asymptotic fee. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

variable {Z₀ t : ℝ} {a : Input F} {z : State} {u : Label F} {γ : Service F}

def Inspect (γ : Service F) : Row (Input F) Output := fun x y t =>
  ∃ c, M1.Process x.1 (M1.process x.1) c ∧ c ≤ t ∧
    ∃ z, Sweep γ (board x) z t ∧ y = z.1

theorem pay_inspect (g : Bill F γ) : Bill F (Inspect γ) := by
  apply Bill.uniform
  intro J x y t h
  choose c v m z p o using h
  have u : Budget t := fun i => (v i).1.trans (m i)
  have d : ∀ i, ((source (x i).1.1).1:ℝ) ≤ t i := fun i => (v i).2.1.trans (m i)
  have y₀ := (Fixed.var.fst.paid x u).seq ((M1.pay_process.paid v).mono m)
  have b : Paid F x (fun i => board (x i)) t :=
    ((pay_env u d).pair (y₀.thenFixed Fixed.var.fst u)).pair (pay_seed u d)
  exact ((b.seq ((pay_sweep g).paid p)).thenFixed Fixed.var.fst u).congr
    (fun i => (o i).symm)

def fee (χ : I → Bool) (Z₀ : ℝ) := 3 * localBill χ Z₀

theorem fee_lower (χ : I → Bool) (u : 1 ≤ Z₀) :
    ((2 * N I * NR15.Root.DNS.Spine.R χ:ℕ):ℝ) ≤ fee χ Z₀ := by
  rw [fee,localBill,N,NR15.Root.DNS.Spine.R]
  push_cast
  have k : (2:ℝ) ≤ 3 * Z₀ := by linarith
  calc
    _ = 2 * ((Fintype.card I+1:ℝ)*(#(dark χ univ)+1:ℝ)) := by ring
    _ ≤ (3*Z₀) * ((Fintype.card I+1:ℝ)*(#(dark χ univ)+1:ℝ)) := mul_le_mul_of_nonneg_right k (by positivity)
    _ = _ := by ring

theorem spend_le_fee (χ : I → Bool) (u : 1 ≤ Z₀) :
    spend χ univ Z₀ ≤ fee χ Z₀ := by
  rw [spend,card_univ,fee,localBill,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans u)
  nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I),
    Nat.cast_nonneg (α:=ℝ) #(dark χ univ)]

theorem inspect (b : Engine γ n Z₀) (p : Valid K h e χ f ρ a)
    (y : Fintype.card I ≤ n) (w : 1 ≤ Z₀) :
    ∃ o A, Inspect γ a o (fee χ Z₀) ∧ LexNormal K h univ f ρ A ∧
      LinearIndependent F (emitted A) ∧ Shows e h A o := by
  have c := M1.process_cost p.actual p.stars p.graded p.single p.source
  have u := fee_lower χ w
  obtain ⟨z,m,⟨_,_,⟨_,s⟩,o,_⟩⟩ :=
    sweep_ok b p y w (c.1.trans u) (spend_le_fee χ w)
  exact ⟨z.1,_,⟨_,c,u,z,m,rfl⟩,⟨_,s.flag⟩,s.rows.indep,o⟩

end NR15.Tier.OA
