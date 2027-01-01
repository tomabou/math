import FastLDMI.Blocking.Pipe.Tree.LocalSurvey

/-! The pre-pivot directional response is computed before overwriting the selected site's square. -/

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

def direct (θ : MM.Kernels) (B : Sq K N) (X : Arms.Site (Fin N) K) (P : Finset (Fin N)) :=
  let m := Archive.meet X.zone P
  let u := flags m.value
  let a := compact u.value
  let f := Needle.fire θ.wide B X.normal a.value.index
  Result.mk f.value (fields 3+callWith 2+m.cost+callWith 1+u.cost+callWith 1+a.cost+
    fields 3+callWith 4+f.cost+produce 1)

theorem direct_ok (a : Permit θ N q C)
    (v : Used g A X (selected P X)) (c : Arms.Clean g A X.zone)
    (r : Arms.Agree A B X.zone) :
    SameLine (X.zone \ P) (direct θ B X P).value (Arms.Restore.wire A X (selected P X)) := by
  let w := flags (selected P X)
  have e : mask w.value = selected P X := flags_value _
  have t := Needle.fire_ok a (MM.Schur.compact_chosen w.value)
    (show Used g A X (mask w.value) by rw [e];exact v) c r
    (show X.zone \ P ⊆ X.zone from sdiff_subset)
  rw [e] at t
  rw [direct,Archive.meet_eq]
  exact t

theorem direct_time (a : Permit θ N q C) (v : Used g A X (selected P X)) :
    (direct θ B X P).cost ≤ 1000*C*(N*q*(selected P X).card) + 200*N := by
  let w := flags (selected P X)
  have h := MM.Schur.compact_chosen w.value
  have y : (compact w.value).value.size = (selected P X).card :=
    h.card.trans (congrArg Finset.card (flags_value _))
  have f := Needle.fire_time a (by rw [y];exact card_pos.mpr v.packet.nonempty) h.le
    B X.normal (compact w.value).value.index
  conv at f => rhs;rw [y]
  have s := Physical.compact_local w.value
  rw [y] at s
  have r := y ▸ h.le
  have b := (Nat.mul_le_mul_right (selected P X).card
    (Nat.le_mul_of_pos_right N a.root_pos)).trans (Nat.le_mul_of_pos_left _ a.charge)
  have u := Nat.mul_le_mul_right (selected P X).card r
  have t := a.positive
  have v₀ := card_pos.mpr v.packet.nonempty
  rw [direct,Archive.meet_eq]
  simp only [flags_time,callWith,sendArgs,pass1,fetch1,produce,returnArgs,
    fields,store1]
  simp only [w,Restore.selected] at *
  ring_nf at f s b u ⊢
  omega

end Patch

end
end FastLDMI.Blocking.Tree
