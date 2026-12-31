import Rank2.Prime.PlateScan

/-! Quadratic final scan, including all quadruples in a tree rectangle. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}

theorem issue_time (T : Tariff m) :
    Fintype.card (Index m) * (65536+1) ≤ T.limit 256 := by
  simp only [Index,Four,Fintype.card_prod,Fintype.card_fin]
  apply le_trans _ (Nat.mul_le_mul_left 256 T.work)
  unfold area allowance
  nlinarith [Nat.zero_le m, Nat.zero_le (m*m)]

def finalScan (need : Bool) (E : Supply d m) : TestTree d m :=
  Frag.seek (testIssue d) (applyIssue need E) (pass E.o)

theorem finalScan_ok {μ : Fin m → ℕ} (ha : Available E T need) (hr : Ready g h z W)
    (hw : Picture W) (hp : Anchors W p q) (hs : Planted W E.o τ μ) (σ : Fin m → Fin m) :
    Executes T g h 369 (finalScan need E) (((z,W),p,q),σ,τ) (Check W (slots need) (Sound W)) := by
  have h₁ : roof 65536 h ≤ T.horizon 369 h := (T.static (by decide : 65536 ≤ allowance)).trans
    (T.slope _ (by decide : 1 ≤ 369))
  have h₂ : T.horizon 113 h ≤ T.horizon 369 h := T.slope _ (by decide)
  have ht : T.limit 369 = T.limit 256 + T.limit 113 := T.limit_add 256 113 
  rw [Executes,ht]
  apply Yields.weaken _ (Nat.add_le_add_right (issue_time T) _) le_rfl
  apply Yields.seek (fun a => (issue_ok hr hw.standard p q σ τ a).weaken le_rfl h₁)
  · intro a he
    exact Yields.weaken (issue_act ha hr hw hp he) le_rfl h₂
  intro he
  have hv := hs.sound hw.standard hw.prime hw.active hw.kind hp.off hw.shadow (plates he)
  exact Yields.weaken (accept E.o hv (T:=T) (h:=h)) (Nat.mul_le_mul_right _ (by decide : 1 ≤ 113))
    (T.slope _ (by decide : 1 ≤ 369))

end Scan

end Rank2.Prime
