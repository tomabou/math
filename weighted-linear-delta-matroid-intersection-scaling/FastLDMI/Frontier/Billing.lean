import FastLDMI.Frontier.Contact

/-!
# Payment for one stored vertex and sparse row certificates
-/

namespace FastLDMI.Polar.Frontier.Storage

open Numeric.Entry.Code Numeric.Entry.Code.Expr
open Matrix
open scoped Matrix

noncomputable section
variable {K A : Type} [Field K] {m : ℕ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

local macro "packet_cost" : tactic =>
  `(tactic| (simp only [update,linear,skew,product,initial,patch,switch,init,diagonal,blank,
      mat,tab,cell,lookup,Expr.get,Expr.eq,Expr.l,Expr.r,Expr.here,Expr.zero,Expr.one,
      eadd,emul,eneg,Expr.sub,Expr.bound,Key.bound,Key.full]; try nlinarith))

theorem init_bound (K : Type) [Field K] (m : ℕ) :
    (init K m).bound ≤ 2000 * (m+1)^2 := by packet_cost

theorem switch_bound (K : Type) [Field K] (m : ℕ) :
    (switch K m).bound ≤ 100 := by packet_cost

theorem patch_bound (K : Type) [Field K] (m : ℕ) :
    (patch K m).bound ≤ 2000 * (m+1)^2 := by packet_cost

theorem update_bound (K : Type) [Field K] (m : ℕ) :
    (update K m).bound ≤ 2000 * (m+1)^2 := by packet_cost

theorem apply_update (p : Packet (Fin m) K) (W : Square m K) :
    (update K m).run.Under (store p,W) (store (p.absorb W)) (2000*(m+1)^2) :=
  ⟨_,⟨rfl,rfl⟩,((update K m).time_le _).trans (update_bound _ _)⟩

theorem apply_patch (p : Packet (Fin m) K) (r : Fin m → K) :
    (patch K m).run.Under (store p,r) (store (p.add r)) (2000*(m+1)^2) :=
  ⟨_,⟨rfl,rfl⟩,((patch K m).time_le _).trans (patch_bound _ _)⟩

theorem apply_switch (p : Packet (Fin m) K) (i : Fin m) :
    (switch K m).run.Under (store p,i) (store (p.choose i)) 100 :=
  ⟨_,⟨rfl,rfl⟩,((switch K m).time_le _).trans (switch_bound _ _)⟩

end
end FastLDMI.Polar.Frontier.Storage
