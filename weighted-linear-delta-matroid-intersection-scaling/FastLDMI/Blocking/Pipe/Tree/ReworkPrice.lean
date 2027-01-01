import FastLDMI.Blocking.Pipe.Tree.Reconfigure

/-! Accounting by occupied size and distinct selected physical axes. -/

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

def unitFee (C k N q h : ℕ) :=
  (202000*C+2*expense k+1000)*(N+1)+1400*C*q*h

def packetFee (C N q : ℕ) := 1000*C*N*q

def bill (C k q : ℕ) (pkt : Physical.Packet K N)
    (U : Finset (Fin N)) (jobs : List (RequestArm N K)) :=
  unitFee C k N q pkt.size * jobSize jobs +
    packetFee C N q * (jobZones jobs ∩ U).card + rebuildNil

def Separate (jobs : List (RequestArm N K)) :=
  jobs.Pairwise fun a r => Disjoint a.group.site.zone r.group.site.zone

theorem Separate.head (e : Separate (a₀::as₀)) :
    Disjoint a₀.group.site.zone (jobZones as₀) := by
  apply disjoint_left.mpr
  intro i m d
  obtain ⟨Y,y,h⟩ := mem_jobs.mp d
  exact disjoint_left.mp ((List.pairwise_cons.mp e).1 Y y) m h

theorem bill_cons (e : Separate (a₀::as₀)) :
    bill C k q pkt U (a₀::as₀) =
      unitFee C k N q pkt.size * a₀.group.size +
        packetFee C N q * (Restore.selected U a₀.group.site).card + bill C k q pkt U as₀ := by
  have d := e.head.mono (inter_subset_left (s₂:=U)) (inter_subset_left (s₂:=U))
  unfold bill
  rw [jobSize_cons,jobZones_cons,union_inter_distrib_right,card_union_of_disjoint d]
  unfold Restore.selected
  ring

theorem bill_total (e : jobSize as₀ ≤ N) :
    bill C k q pkt U as₀ ≤
      (202000*C+2*expense k+1000)*(N+1)*jobSize as₀ +
      1400*C*q*pkt.size*N + packetFee C N q*U.card + rebuildNil := by
  have v := Nat.mul_le_mul_left (1400*C*q*pkt.size) e
  have d := Nat.mul_le_mul_left (packetFee C N q)
    (card_le_card (inter_subset_right (s₁:=jobZones as₀) (s₂:=U)))
  unfold bill unitFee
  rw [add_mul]
  omega

end
end FastLDMI.Blocking.Tree
