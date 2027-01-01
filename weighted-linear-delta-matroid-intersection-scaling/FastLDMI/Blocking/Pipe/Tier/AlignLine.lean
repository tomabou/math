import FastLDMI.Blocking.Pipe.Tier.Align

/-! The regrouping search receives the restricted representative of the true response line. -/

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

open Arms.Restore

variable (e : Permit θ N r C) (w : Obligation g A B U p z₀ pkt Y) (b₀ : Room s A U pkt Y)
include e w b₀

theorem same_line : SameLine (Y.site.zone \ U)
    (Stretch.bearing s θ B (selected U Y.site) Y.site.normal).value
    (Restore.wire A Y.site (selected U Y.site)) := by
  refine Stretch.bearing_good e w.given.used w.given.saved w.given.clean b₀.sound ?_
  intro i h
  obtain ⟨m,n⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨m,fun g => n (mem_inter.mp g).2⟩

theorem surveyed (t : align s axis g θ B Y U pkt R m) : Restored g A U pkt Y R := by
  obtain ⟨k,u,rfl⟩ := t
  rw [Archive.meet_eq] at u
  obtain ⟨r,_,x⟩ := Patch.prepared e w.given
  have v := u.correct x (same_line e w b₀)
  exact Patch.survey_congr (r.symm.sub sdiff_subset) w.given.after.alt v.1

theorem bearing_price :
    (Stretch.bearing s θ B (selected U Y.site) Y.site.normal).cost ≤
      800*(N+1)*(Y.size+1) + 600*C*(Y.size*(pkt.size+4)*r) := by
  have d := w.given.used.packet
  have a := Latch.active b₀.sound d.sub (d.broken w.given.clean)
  have h : (selected U Y.site).card ≤ Y.size := (card_le_card d.sub).trans_eq w.size.symm
  have z := (card_le_card (s.trim_sub (Q:=selected U Y.site))).trans h
  exact (Stretch.bearing_time e a _ _).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul z b₀.short))))

end Work

end
end FastLDMI.Blocking.Tree.Tier
