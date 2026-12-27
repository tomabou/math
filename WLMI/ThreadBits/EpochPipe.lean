import WLMI.ThreadBits.EpochAccess

/-! # Every segment of the balanced reader line, regardless of the reader state -/
noncomputable section
namespace WLMI.ThreadBits.EpochChecks
open WLMI.History WLMI.Height WLMI.Panel WLMI.Epoch WLMI.Model
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b τ l j m r a h b₀ j₀ M χ : ℕ} {J : Bands.Rack K n h}
    {E : Engine J d k l b₀ j₀ M χ τ} {α : Weave.Good K l} {w : Base K n d}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open WLMI.Chase (Node)
open WLMI.Twin (pair same)
open WLMI.ThreadBits.Readers (Access Any Device Place Fixed Piped)

variable {u : ℕ} {W : Bands.Tile K l d k m u χ}

structure Good (C : Machine K) (α : Weave.Good K l) (b j : ℕ)
    (W : Bands.Tile K l d k m u χ) : Prop where
  twin : Twin.Records.WLMI.Bands.Tile C.link W W
  first : Mixed.Ready C α (TileChecks.price C d k b) j W.first
  second : Mixed.Ready C α (TileChecks.price C d k b) j W.second

theorem Good.device (hw : Good C α b j W) (L : Laws C)
    (hm : Mirror C J) (hn : 0 < n) (lo M : ℕ)
    (hu : u ≤ 2^j) (he : M*u ≤ 2*k) (hj : Panels.queryFee C d k b ≤ j) :
    Device C j (deck hm hn d k l) (On C α b) (node n) (Pending.vec C (d+k)) (Row C j)
      (Bands.device J hn W lo M) := by
  refine ⟨Twin.Proofs.WLMI.Bands.device C.link J J hm hn W W hw.twin lo M,
    fun x f hx => TileChecks.device L hm hn W hw.twin lo M hu hw.first hw.second x f hx.1 hx.2,?_⟩
  intro x f hx i
  change Row C j (Bands.group hn W lo M (x.1,x.2.1,f) i)
  rw [hx.1,Bands.group_ok hn W α]
  intro a
  exact C.bound ((Panels.queryJoint hn x.2.1 lo he hx.2 (f i)).mono hj) ⟨a,rfl⟩

theorem pipe (hJ : Balanced J) (L : Laws C) (hm : Mirror C J) (hn : 0 < n)
    (t : Bands.Supplied K l d k b₀ j₀ χ) (lo cap : ℕ)
    (ht : ∀ i hi, Good C α b j (t i hi))
    (hp : 0 < M) (he : M*2^j₀ ≤ 2*k)
    (hw : 2*k ≤ 2^j) (hf : Panels.queryFee C d k b ≤ j) :
    Piped C j (deck hm hn d k l) (On C α b) (node n)
      (Bands.assembleCode J hn t lo M cap) := by
  induction j₀ generalizing lo with
  | zero =>
    simp only [pow_zero,mul_one] at he
    exact (hJ.solo L hm hn α χ lo he hf).single L
  | succ g ih =>
    let w := M*2^g
    let s : Bands.Supplied K l d k b₀ g χ := fun i hi => t i (Nat.lt_succ_of_lt hi)
    have hs : ∀ i hi, Good C α b j (s i hi) := fun i hi => ht i (Nat.lt_succ_of_lt hi)
    rw [pow_succ'] at he
    have hg : w ≤ 2*k := by unfold w; exact (Nat.mul_le_mul_left M (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans he
    have hu : 2*2^g ≤ 2^j := (Nat.le_mul_of_pos_left _ hp).trans (he.trans hw)
    have hsite : Place C (deck hm hn d k l) (node n) (Bands.site J d k l lo (2*w)) :=
      ⟨Twin.Proofs.WLMI.Bands.site C.link J J hm d k l lo (2*w),site J d k l lo (2*w)⟩
    have hi : Fixed C (deck hm hn d k l) (node n)
        (Bands.startNode J hn (d:=d) (k:=k) (l:=l)) :=
      ⟨Twin.Proofs.WLMI.Bands.startNode C.link J J hm hn,rfl⟩
    intro X J' S p hp'
    exact Readers.line L (ih s (lo+w) hs hg) (ih s lo hs hg) hsite
      (hJ.cross L hm hn α d k M χ lo w b j)
      ((ht g (Nat.lt_succ_self _)).device L hm hn lo M hu he hf) hi cap hp'

end WLMI.ThreadBits.EpochChecks
end
