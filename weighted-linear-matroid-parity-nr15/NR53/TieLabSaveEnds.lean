import NR53.TieLabSavePay

/-! Rule three pays for its own work and a possible later re-entry. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
open Period.Stock
variable {r n m t h j l : ℕ} {b f : NR53.Counts}
variable (e : Guard.Kit F δ) (z : Solver F δ)
variable {D : Board F} (y : Trip F)

section
variable {B : Board F}

theorem premium_charge (a : wallet x u D ≤ wallet x u B)
    (t : C ≤ premium e z u N)
    (p : 1 + available x u D ≤ 2*b.special + available x u B) :
    C + held e z x u N D ≤ held e z x u N B + charge e z x.1.rows u N b := by
  have m := amount_le (N:=N) (u:=u) e z a
  have h := mul_le_mul_of_nonneg_right
    (show 1+(available x u D:ℝ) ≤ 2*(b.special:ℝ)+(available x u B:ℝ)
      by exact_mod_cast p) (premium_nonnegative (u:=u) (n:=N) e z)
  have g : 0 ≤ amount e z u N (gain x.1.rows u b) := price_pos
  unfold held charge
  linarith only [m,h,g,t]

theorem Trip.special_receipt (w : y.branch = true) :
    Receipt e z y.x y.c y.u y.N y.b (y.fastBoard e) specialFee (y.peak e) := by
  obtain ⟨_,j,q⟩ := y.independent e w
  have h : Prefix y.x.1.matrix y.c y.sight (view y.x (y.fastBoard e)) specialFee :=
    (Prefix.start y.good.ready.valid).more j
  have a := available_le y.x y.u (y.fastBoard e)
  refine ⟨h,?_,premium_charge e z (wallet_le h q) (peak_cost e z y) ?_⟩
  · simp only [timeRoom,specialFee]
    omega
  simp only [specialFee]
  omega

end

/-! A middle invocation spends its entry token and returns below the band or at a special instruction. -/
theorem Solver.receipt (a : Call F)
    (v : Opened a.x a.c (view a.x a.b)) :
    ∃ b, Receipt e z a.x a.c a.u a.N a.b (z.out a) b
      (Guard.bill δ a.u a.N 0 (a.u^15) + z.bill a) := by
  have g := z.correct a
  obtain ⟨q,t⟩ := g.paid
  have k := available_zero g.out
  have r := available_one a.mid.lower a.mid.regular
  refine ⟨q,t.history,?_,premium_charge e z (wallet_le t.history g.shorter)
    (middle_cost e z a v) ?_⟩ <;> omega

end NR53.Branched.Rescan.Outer
