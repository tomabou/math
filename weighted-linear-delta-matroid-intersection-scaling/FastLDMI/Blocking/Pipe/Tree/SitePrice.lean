import FastLDMI.Blocking.Pipe.Tree.ReworkPrice

/-! One group's reprojection, resplitting, and list overhead fit the stated unit charges. -/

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

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

theorem site_price (l : Permit θ N q C)
    (a : Obligation g A B U p z₀ pkt Y)
    (t : Patch.regrouping axis g θ B Y.site U pkt R m)
    (x : Expanded axis g (Patch.corrected A pkt) B₁ k p q b R z₁ ll z₂ n)
    (rr : List (Group N K)) (j : ℕ) :
    rebuildAdd ll rr m n j ≤ unitFee C k N q pkt.size * Y.size +
        packetFee C N q * (Restore.selected U Y.site).card + j := by
  have h := Patch.expense l a.given t
  rw [← a.size] at h
  have s := a.shrink (Patch.surveyed l a.given t)
  have u := x.time.trans (Nat.mul_le_mul_left _ (show R.card+1 ≤ Y.size by omega))
  have r := (mass_length ll).trans x.total.le
  have c := concat_cost ll rr
  have o : Y.size ≤ N := by rw [a.size];simpa using card_le_univ Y.site.zone
  have d := Nat.mul_le_mul_left C (Nat.mul_le_mul_right Y.size o)
  have v := Nat.le_mul_of_pos_right N (show 0 < Y.size by omega)
  suffices m + n + j + 20*Y.size + 150 ≤ unitFee C k N q pkt.size * Y.size +
        packetFee C N q * (Restore.selected U Y.site).card + j by
    unfold rebuildAdd
    scalar_charges
  unfold unitFee packetFee
  ring_nf at h u d v ⊢
  omega

end
end FastLDMI.Blocking.Tree
