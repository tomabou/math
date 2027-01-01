import FastLDMI.Blocking.Pipe.Tree.Reopened

/-! A selected site's costs consist of its square, its share of the common pivot rank, and its own selected support. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

namespace Patch
variable {f : Fin m → Fin N} {u₀ : Square m K} {xs : List (Physical.Stroke N K)}
  {w₀ : Flags N} {z₀ : Physical N K} {b₀ : Physical.Packet K N}

open Arms.Restore
variable {g : Fin N → Fin N} {X : Arms.Site (Fin N) K} {p₀ : Fin N → K}
  {axis : Axis (Fin N)} {G₀ : Sq K N}

theorem expense (a : Permit θ N q C) (w : Given g A B X P z₀ b₀)
    (v : regrouping axis g θ B X P b₀ R n) :
    n ≤ 200000*C*(X.zone.card*X.zone.card) +
      1400*C*(X.zone.card*q*b₀.size) + 1000*C*(N*q*(selected P X).card) + 500*N := by
  obtain ⟨k,u,rfl⟩ := v
  have r := (u.correct (prepared a w).2.2 (direct_ok a w.used w.clean w.saved)).2
  have b := direct_time (B:=B) a w.used
  have p := w.used.packet.nonempty.mono w.used.packet.sub
  have h := time a p B b₀
  rw [w.update.count] at h
  have y := Nat.le_mul_of_pos_right X.zone.card (card_pos.mpr p)
  have z := Nat.le_mul_of_pos_left (X.zone.card*X.zone.card) a.charge
  have t := card_pos.mpr p
  have m := a.positive
  simp only [replenish,callWith,sendArgs,fields,pass1,produce,returnArgs,store1,fetch1]
  ring_nf at r b h y z ⊢
  omega

end Patch

end
end FastLDMI.Blocking.Tree
