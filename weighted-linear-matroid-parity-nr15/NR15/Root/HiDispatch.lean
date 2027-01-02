import NR15.Root.HiTrigger
import NR15.Root.HiRoutine

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}

namespace Glide
variable (U : I → Trigger H c) (d : 0 < δ) (P : Program H δ c)
  (a : 4194304 ≤ c) (z : 5000 ≤ l) (k₀ : k+1 ≤ l) (b₀ : H.k ≤ l)
local notation "V" => (fun i => Trigger.cell (U i))
local notation "B" => (fun i => Signal.v (Trigger.toSignal (U i)))
local notation "S" => (fun i => Trigger.s (U i))
local notation "R" => (fun i => Epoch.factor (lift l) (total (size (Body.t (B i)))))
local notation "Q" => (fun i => Cell.code (V i))


include d a z P k₀ b₀
theorem dispatch (e : ∀ i, (U i).first = true) :
    ∃ W : I → Cell H, ∃ T : I → ℝ, (∀ i, Ended (U i) (W i) δ k (lift l) (T i)) ∧
      Paced F Q (fun i => (W i).code) T R := by
  obtain ⟨m,g,r⟩ := routine (fun i => (U i).toSignal) d a z k₀ b₀ e
  have p := fun i => (U i).well
  have q := fun i => (g i).2
  have y := Cell.operate B (fun i => (B i).code) _ m r P id S p q
  have h (i) := (V i).maintenance (m i) P (p i) (q i) (r.bill i)
  let T i := (V i).fee (m i) + (U i).pool δ (lift l)
  have v (i) : 1 ≤ (V i).fee (m i) := by
    obtain ⟨d,u,v,w⟩ := (h i).2.1
    unfold Cell.fee
    linarith only [d,u,v,w]
  refine ⟨fun i => (V i).next (m i),T,fun i =>
    ⟨(g i).1,(h i).1,le_add_of_nonneg_left (zero_le_one.trans (v i)),?_⟩,?_⟩
  · have t := (h i).2.2
    have e₀ : allowance δ (lift l) (V i).body.t 0 = (U i).pool δ (lift l) := by
      rw [Trigger.pool,ite_eq_left (e i),allowance,mul_zero,add_zero]
      rfl
    rw [e₀] at t
    have j := (U i).covers (l:=lift l) d.le
    unfold T
    linarith only [t,j]
  have o := Paced.input (F:=F) (a:=Q) (T:=T) («Q»:=R)
  exact (o.pair o.fst).seq (y.mono (fun i =>
    le_add_of_nonneg_right (zero_le_one.trans ((U i).covers d.le))))

end Glide
end NR15.Root.High
