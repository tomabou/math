import FastLDMI.Blocking.Pipe.Tier.Payout

/-! A shorter list of pending products remains a valid representation throughout local engine installation. -/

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

variable {s : Latch (Fin N)}
variable {quota acc : ℕ} {f : Forecast N K} {y : Stack N K} {r₁ : Authority N K}
namespace Rewind

def rewind (h : ℕ) (z : Physical N K) : Physical N K :=
  ⟨⟨z.table.base,z.table.pending.drop h⟩,z.coeff⟩

@[simp] theorem rewind_zero (z : Physical N K) : rewind 0 z = z := by simp [rewind]

theorem issued (h : ℕ) (z : Physical N K) (X : Group N K) :
    rewind h (X.draw z).value = (X.draw (rewind h z)).value := by
  simp only [rewind,Group.draw,Physical.paint,Physical.paintPending,walk_value,List.map_drop]

theorem install (r : Install axis g B k D b z₀ ll c z₁ m) (b₀ : Stock g A B₁ k p z₂ ll)
    (a : (rewind h z₀).Represents B₂) : (rewind h z₁).Represents B₂ := by
  induction r with
  | nil => exact a
  | cons _ v _ ih =>
    rw [equip_eq] at v
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj v
    apply ih (fun _ y => b₀ _ (.tail _ y))
    rw [issued]
    exact Physical.paint_represents (b₀ _ (.head _)).suits.good _ a

theorem expand (r : Tree.Expand axis g B k S b z₀ ll c z₁ m) (b₀ : Stock g A B₁ k p z₂ ll)
    (a : (rewind h z₀).Represents B₂) : (rewind h z₁).Represents B₂ := by
  cases r with | run _ _ v => exact install v b₀ a


end Rewind

end
end FastLDMI.Blocking.Tree.Tier
