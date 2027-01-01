import FastLDMI.Blocking.Pipe.Tier.AlignLine

/-! Every charged site cost depends on its own size and on the small global pivot width. -/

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

def rate (C k N r h : ℕ) :=
  (410000*C + 2*expense k + 1000)*(N+1) + 2000*C*r*(h+4)

theorem price (e : Permit θ N r C) (w : Obligation g A B U p z₀ pkt Y)
    (b₀ : Room s A U pkt Y) (t : align s axis g θ B Y U pkt R m) :
    m ≤ 200000*C*((N+1)*(Y.size+1)) + 2000*C*Y.size*r*(pkt.size+4) := by
  obtain ⟨j,h,rfl⟩ := t
  rw [Archive.meet_eq] at h ⊢
  have y := (h.correct (Patch.prepared e w.given).2.2 (same_line e w b₀)).2
  have a := bearing_price e w b₀
  have z := Patch.time e w.nonempty B pkt
  rw [w.given.update.count] at z
  have x : Y.size ≤ N := by rw [w.size];simpa using card_le_univ Y.site.zone
  have u := Nat.mul_le_mul_right (Y.size+1) (Nat.add_le_add_right x 1)
  have g := Nat.mul_le_mul_left C u
  have b := Nat.le_mul_of_pos_left ((N+1)*(Y.size+1)) e.charge
  rw [←w.size] at y z
  simp only [callWith,fields,sendArgs,fetch1,pass1,produce,store1,returnArgs]
  unfold Restore.selected at a
  ring_nf at y a z u g b ⊢
  omega

end Work

end
end FastLDMI.Blocking.Tree.Tier
