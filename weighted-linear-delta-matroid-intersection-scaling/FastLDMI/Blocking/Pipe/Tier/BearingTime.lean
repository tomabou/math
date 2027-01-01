import FastLDMI.Blocking.Pipe.Tier.Bearing

/-! The variable part of a compressed directional solve is proportional to local size times effective width. -/

namespace FastLDMI.Blocking.Tree.Tier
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

variable {s : Latch (Fin N)} {W X Y Q : Finset (Fin N)}
  {D E : Sq K N} {x₀ x₁ x₂ : Physical N K}

open MM.Schur (selector Chosen)
open Arms.Restore
namespace Stretch
variable {f : Fin N → K} {v₀ : Fin k → K} {y : Fin k → Fin N} {w : Flags N}
  {τ : MM.Seed} {g : Fin N → Fin N} {G₀ : Site (Fin N) K}

theorem bearing_time (a : Permit θ N q C) (u : (s.trim Y).Nonempty)
    (B : Sq K N) (f : Fin N → K) :
    (bearing s θ B Y f).cost ≤ 800*(N+1)*(Y.card+1) +
      600*C*((s.trim Y).card*(s.trim Y).card*q) := by
  let p := flags (s.clip Y).value.1
  have e : mask p.value = s.trim Y := by unfold p; rw [flags_value,Latch.clip_value]
  have h := MM.Schur.compact_chosen p.value
  have d := h.card.trans (congrArg card e)
  have v := compact_price p.value
  rw [e] at v
  have z := fire_time a (by rw [d];exact card_pos.mpr u)
    h.le B (normals s B Y f).value (compact p.value).value.index
  conv at z => rhs;rw [d]
  have m := normals_time s B Y f
  have r := s.clip_time Y
  have g := Nat.mul_le_mul_left (N+1) (card_le_card (s.trim_sub (Q:=Y)))
  have j := card_le_card (s.trim_sub (Q:=Y))
  unfold p at z v
  simp only [bearing,flags_time,callWith,fields,sendArgs,pass1,fetch1,store1,produce,returnArgs]
  ring_nf at z v m r g ⊢
  omega

end Stretch

end
end FastLDMI.Blocking.Tree.Tier
