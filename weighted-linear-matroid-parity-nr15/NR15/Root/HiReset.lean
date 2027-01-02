import NR15.Root.HiDispatch
import NR15.Root.HiRestart
import NR15.Root.HiLongStep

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


theorem Trigger.large {u : Trigger H c} (e : u.first ≠ true) :
    u.pool δ l = Epoch.reserve δ l (size u.t) := ite_eq_right e

include d a z P k₀ b₀
theorem reset (e : ∀ i, (U i).first ≠ true) :
    ∃ W : I → Cell H, ∃ T : I → ℝ, (∀ i, Ended (U i) (W i) δ k (lift l) (T i)) ∧
      Paced F Q (fun i => (W i).code) T R := by
  have big := lift_big l
  have j := b₀.trans big
  obtain ⟨w,p,h⟩ := extend (fun i => (U i).toSignal) d a (z.trans big) e
  let T i := 2*(U i).pool δ (lift l)
  have base (i) : Epoch.reserve δ (lift l) (size (B i).t) ≤ T i := by
    have z := (U i).covers (l:=lift l) d.le
    unfold T
    rw [Trigger.large (e i)] at z ⊢
    change Epoch.reserve δ (lift l) (size (U i).t) ≤ _
    linarith only [z]
  refine ⟨fun i => Cell.install H (w i),T,fun i =>
    ⟨p i,Cell.installed P _ (p i).out,?_,?_⟩,?_⟩
  · rw [Trigger.large (e i)];exact base i
  · have m := Cell.held (k:=k) P (w i) (p i).out j
    rw [(p i).stage] at m
    have s := increase_cost (δ:=δ) (k:=k) (v:=(B i)) (p i).stage (p i).cost
    have v := (P.bounded _ _ _ (U i).live).1
    have u : 256*Epoch.rate δ (k+1) (size (U i).t) ≤ Epoch.reserve δ (lift l) (size (U i).t) := by
      have t := high_price (δ:=δ) (U i).t (k+1) (lift l) 256 (k₀.trans big)
        (by unfold lift;omega)
      rw [Nat.cast_ofNat] at t
      exact t.trans ((sized _).budget d.le _)
    unfold T
    rw [Trigger.large (e i)]
    change _ ≤ (B i).credit δ k + H.credit (size (U i).t) (U i).v.d (U i).s + _
    change (w i).credit δ k ≤ (B i).credit δ k + 256*Epoch.rate δ (k+1) (size (U i).t) at s
    linarith only [u,s,v,m]
  have g := (Paced.input (F:=F) (a:=Q) (T:=T) («Q»:=R)).fst.seq (h.mono base)
  exact g.thenPaid ((Cell.pay_install P w (fun i => (p i).out) j).mono
    (fun i => by rw [(p i).stage];exact base i))

end Glide
end NR15.Root.High
