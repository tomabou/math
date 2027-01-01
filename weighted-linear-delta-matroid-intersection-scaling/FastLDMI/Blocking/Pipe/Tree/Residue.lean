import FastLDMI.Blocking.Pipe.Tree.JobPotential

/-! Each reopened part omits a full nonempty packet. -/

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

def Restored (g : Fin N → Fin N) (A : Sq K N) (U : Finset (Fin N))
    (pkt : Physical.Packet K N) (Y : Group N K) (R : Finset (Fin N)) :=
  Restore.Surveyed g (Patch.corrected A pkt) U Y.site
    (Restore.wire A Y.site (Restore.selected U Y.site)) R

theorem Restored.sub (x : Restored g A U pkt Y R) : R ⊆ Y.site.zone \ U := by
  obtain ⟨_,_,_,_,w⟩ := x
  exact fun _ m => ((w _).mp m).1

theorem Restored.clean (x : Restored g A U pkt Y R) :
    Arms.Clean g (Patch.corrected A pkt) R := by
  have s := x.sub
  obtain ⟨_,_,_,h,w⟩ := x
  apply h.clean.restrict s
  intro i m j e
  obtain ⟨a,d⟩ := (w i).mp m
  exact (w j).mpr ⟨h.clean.whole _ a _ e,fun t v k => d _ v ((h.active _ v).whole _ k _ e.symm)⟩

theorem Obligation.shrink (d : Obligation g A B U p z₀ pkt Y)
    (x : Restored g A U pkt Y R) : R.card+2 ≤ Y.size := by
  have k := d.given.used.packet.whole.even d.given.clean.binary
  have l := card_pos.mpr d.hit
  have y := card_le_card x.sub
  have e := card_inter_add_card_sdiff Y.site.zone U
  rw [d.size]
  unfold Restore.selected at k l
  omega

theorem Restored.credits (d : Obligation g A B U p z₀ pkt Y)
    (x : Restored g A U pkt Y R)
    (f : Expanded axis g (Patch.corrected A pkt) B₁ k p q b R z₁ ll z₂ t) :
    reserve ll + Y.size ≤ stake Y.size := by
  have v := d.shrink x
  have e := f.total
  have y : ∀ X ∈ ll, Nat.log 2 X.size + 1 ≤ Nat.log 2 Y.size := by
    intro X m
    have h : 2*X.size ≤ Y.size := by
      by_cases k : 2 < R.card
      · have q := f.balanced k X m;omega
      have q := mass_bound X m;omega
    rw [← Nat.log_mul_base (by decide : 1 < 2) (by unfold Group.size;omega : X.size ≠ 0),
      Nat.mul_comm]
    exact Nat.log_mono_right h
  rw [stake,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_right ((reserve_le _ y).trans (Nat.mul_le_mul_right _ (by omega))) _

end
end FastLDMI.Blocking.Tree
