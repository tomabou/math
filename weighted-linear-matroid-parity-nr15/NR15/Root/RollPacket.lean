import NR15.Root.RollCodes

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

def packet (v : Seed F) (f : Mem F) (P : Leads F) :=
  (evaluate P.1 f,rows v P (source v).1)

def packetJob (F : Type) [Field F] [DecidableEq F] :
    Job F (Seed F × Mem F × Leads F) (Mem F × Grid F) :=
  ((computeJob F).along (fun x => (x.2.2.1,x.2.1)) (by circuit)).seq <|
    ((Job.cycle (bindLine F)).along (fun x =>
      (((x.1.1,x.1.2.2),(source x.1.1).1),fun _ _ => 0)) (by circuit)).seq
      (Job.step (fun x => (x.1.2,x.2)) (by circuit))

def packetCost (P : Leads F) (n m : ℕ) := 1+n+P.1.1*(m+1)+P.2.1*n

include store₀
theorem cost_rows (P : Leads F) :
    rowsFee v₁ P (source v₁).1 ≤ packetCost P (Fintype.card I) (dark χ univ).card := by
  unfold rowsFee
  rw [store₀.all.sum_names store₀.inj (fun i => (codeAt v₁ P i).1 + 1)]
  have t : ∑ i, ((codeAt v₁ P (e i)).1+1) ≤
      ∑ i, (P.2.1+1+(if χ i then P.1.1 else 0)) := by
    refine sum_le_sum fun i _ => ?_
    simp [codeAt,store₀.color,chooseCode]
    cases χ i <;> simp <;> omega
  refine (Nat.add_le_add_left t _).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  unfold packetCost Spine.dark
  simp only [mul_add,mul_one,Nat.cast_id]
  rw [mul_comm P.2.1, mul_comm P.1.1]
  omega

theorem packet_run (P : Leads F) : (packetJob F).Runs (v₁,f₁,P) (packet v₁ f₁ P)
    (packetCost P (Fintype.card I) (dark χ univ).card) := by
  have l : P.1.1 + 1 ≤ packetCost P (Fintype.card I) (dark χ univ).card := by
    unfold packetCost
    rw [mul_add,mul_one]
    omega
  exact ⟨((v₁,f₁,P),evaluate P.1 f₁),⟨rfl,rfl,l⟩,(((v₁,f₁,P),evaluate P.1 f₁),rows v₁ P (source v₁).1),
    ⟨rfl,Job.mono _ (rows_trace _ _ _).run (cost_rows store₀ _)⟩,rfl,
    (Nat.succ_pos _).trans_le l⟩

end NR15.Root.Roll
