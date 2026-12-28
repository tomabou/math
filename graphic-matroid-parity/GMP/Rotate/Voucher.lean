import GMP.Rotate.Finish

/-!
# Prepaying every record of a successful day

Unused days can be discarded. The initial installation consumes an
extra day in the estimate, so the last allowed transition still has
all its credit.
-/

namespace GMP.Epoch

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart GMP.Near.Fixed
open GMP.Direct
open GMP.Hues.Private (Desk)
open GMP.Tour.History (Data)
open GMP.Near.Engine (Batch)
open GMP.Panels.FrozenChart.Printer (resultAt wordAt)

variable {n m k c d j C₁ C₂ C₃ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W V X Y : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {B : h.Bag} {u : Front (Row n m)}
  {cap : ℕ} {g : Row n m → Bool} {roll : Press.Roll W} {ids : Array ℕ}
  {p : Page F} {e : Space F}
  {α : Duo (Space F)} {st : α.Active} {x₁ x₂ : Batch 4} {o : Stock α x₁ x₂}
  {b : Place h F ask c cap} {l l' : Sheet h F}
  {Z : Commit.Positions (Row n m)} {Y₀ : (B.view true).Day Z}
  {rate fund : ℕ} {lk : Link b α x₁ x₂ rate}
  {req : Near.Tier.Request} {box : Desk} {x : Direct.Stamp.Store}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts Press.send Tracks.commit
  Dated.prepare

noncomputable def daily (F : Thick.Device W Data) (n k cap c : ℕ) :=
  NearCost.daily F n k cap c coefficient exponent atlasFactor

noncomputable def allowance (α : Duo (Space F)) (x₁ x₂ : Batch 4) (n k cap c : ℕ) :=
  daily F n k cap c + refresh α x₁ x₂ + Duo.activationCost + 20

noncomputable def budget (b : Place h F ask c cap) (α : Duo (Space F)) (x₁ x₂ : Batch 4) :=
  (k+1)*b.fee + allowance α x₁ x₂ n k cap c

noncomputable def pot (b : Place h F ask c cap) (α : Duo (Space F))
    (x₁ x₂ : Batch 4) (B : h.Bag) := (cap-B.days)*budget b α x₁ x₂

noncomputable def reserve (b : Place h F ask c cap) (α : Duo (Space F))
    (x₁ x₂ : Batch 4) (B : h.Bag) (l : Sheet h F) := history cap l + pot b α x₁ x₂ B

theorem daily_room (F : Thick.Device W Data) (n k cap c : ℕ) :
    Charge.ship n k cap c + workCost n k cap + prepCost F n k cap + k*102 ≤ daily F n k cap c := by
  unfold daily NearCost.daily workCost prepCost Dated.charge
  omega

theorem room (b : Place h F ask c cap) (α : Duo (Space F)) (x₁ x₂ : Batch 4) :
    k*(b.fee+102) + (b.fee+Charge.ship n k cap c+2) + renewal α x₁ x₂ n k cap ≤
      budget b α x₁ x₂ := by
  rw [budget,allowance,renewal,Nat.mul_add k,Nat.succ_mul]
  have := daily_room F n k cap c
  omega

theorem pot_declines (free : B.days < cap) (Y₀ : (B.view true).Day Z)
    (b : Place h F ask c cap) (α : Duo (Space F)) (x₁ x₂ : Batch 4) :
    pot b α x₁ x₂ B = pot b α x₁ x₂ (B.next Y₀) + budget b α x₁ x₂ := by
  rw [pot,pot,show (B.next Y₀).days = B.days+1 from rfl,
    show cap-B.days = cap-(B.days+1)+1 by omega,Nat.succ_mul]

theorem separates (B : h.Bag) (lk : Link b α x₁ x₂ rate)
    (o : Stock α x₁ x₂) (l : Sheet h F) (u : Front (Row n m)) (z : α.Active) :
    balance l o lk (reserve b α x₁ x₂ B l) u z =
      balance l o lk (history cap l) u z + pot b α x₁ x₂ B := by
  rw [balance,balance,reserve,Nat.add_right_comm (history cap l) (pot ..),
    Nat.add_right_comm (_+_) (pot ..)]

end GMP.Epoch
