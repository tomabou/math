import FastLDMI.Blocking.Pipe.Tier.Compose

/-! Execution on the complete queue. Charge all kernel work to the actual site sizes, saving the large global term for only the selected width. -/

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
namespace Work

theorem rebuild (a : Queue g A B k p q b U pkt z₀ z₁ as₀)
    (u : ∀ j ∈ as₀, Room s A U pkt j.group) (axis : Axis (Fin N)) (v : Permit θ N r C) :
    ∃ ll B₂ b₂ z₃ t, Refreshed s axis θ g A B k p q b r C U pkt z₁ as₀ ll B₂ b₂ z₃ t := by
  induction as₀ generalizing B b z₁ with
  | nil => exact ⟨_,_,_,_,_,.nil a axis θ r C s⟩
  | cons j jobs ih =>
    have w := u j (.head _)
    obtain ⟨R,m,l,z,n,h⟩ := start a w axis v
    obtain ⟨_,_,_,_,_,y⟩ := ih (advance a v h) (fun _ t => u _ (.tail _ t))
    exact ⟨_,_,_,_,_,y.cons v a w h⟩

theorem Refreshed.reservation
    (w : Refreshed s axis θ g A B k p q b r C U pkt z₁ (demands P ll) rr B₂ b₂ z₂ t)
    (R : Finset (Fin N)) :
    b ≤ b₂ ∧ b₂ + reserve (retained R P ll ++ rr) ≤ b + reserve ll ∧
      reserve (retained R P ll ++ rr) + jobSize (demands P ll) ≤ reserve ll := by
  have h := w.extent
  have x := w.small
  have v := w.payment
  have u := idle_reserve P R ll
  rw [retained,reserve_append]
  omega


theorem Refreshed.cost
    (w : Refreshed s axis θ g A B k p q b r C U pkt z₁ as₀ rr B₂ b₂ z₂ t)
    (l : jobSize as₀ ≤ N) :
    t ≤ (410000*C+2*expense k+1000)*(N+1)*jobSize as₀ +
        2000*C*r*(pkt.size+4)*N + rebuildNil := by
  have h := w.time
  rw [rate,add_mul] at h
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _) _)

end Work

end
end FastLDMI.Blocking.Tree.Tier
