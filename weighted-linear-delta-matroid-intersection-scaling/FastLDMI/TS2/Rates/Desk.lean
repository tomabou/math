import FastLDMI.TS2.Rates.DeskPrice

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Rates
open Numeric.Dispatch Scaling
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {q : Global.Arithmetic δ}

def Served (β : MM.Bank) (o : Service K) (mode : Bool) (N a c u : ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ a → ∃ b, b ≤ u*mass m c ∧
    Oracle.Valid (o m (strip β m (rows m) (params N m))) a b (Local.access mode m)

namespace Account
variable {mode : Bool} {o : Service K}
  (x : Account q N h C L) (y : L ≤ u) (s : a ≤ 12*N)
  (z : Served q.kernels.menu o mode N a c u)
include x y s z

theorem prepared (p : 0 < m) (t : m ≤ a) :
    ((desk q.kernels N a o).tuning m).Ensures
      (fun v => ((desk q.kernels N a o).sheets m v).Valid mode a (fee u a c))
      (fee u a c*m) := by
  obtain ⟨b,w,r⟩ := z m p t
  have e := t.trans s
  have i := x.strip_limit e (rows m) le_rfl K
  have j := x.strip_limit e m (by unfold rows;omega) K
  have k := Select.solution r i (x.front p e K) (Strip.fin m) (first m)
  refine ⟨?_,x.tuning y p t c⟩
  change (pack q.kernels a o m (Scalar.tune N m).val).Valid _ _ _
  rw [(Scalar.tune_spec x.pos m).1]
  exact ⟨_,_,_,k,j,x.core y p t w⟩

theorem ready :
    Budget (desk q.kernels N a o) mode N a (fee u a c) (L*span a c) := by
  have g := x.cover y a c
  obtain ⟨j,v,r⟩ := x.relax s c K
  refine ⟨⟨?_,⟨j,v,r.trans g⟩,?_,?_⟩,x.wave s c K⟩
  · linarith only [g,x.paid a c,dim a c,Nat.zero_le a]
  · intro n m l n₀ m₀ l₀
    apply (x.wide s c K n₀ m₀ l₀).trans
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 10000))).trans g)
  · intro m p t
    exact x.prepared y s z p t

end Account

end Rates
end
end FastLDMI.TS2
