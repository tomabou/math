import Rank2.PivotLocal.LowRank

/-! A fully charged update using one small inverse, one pivot on a rectangular minor and only thin matrix products. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {m n p d s N w H G v t r b h k : ℕ}
  {I J A B E F K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
  [DecidableEq E] [DecidableEq F] {g : Gauge K}
  {D : Instance m I J K} {W : Finset (Line m)} {Y : Finset I} {Z : Finset J}
  {x y : Fin m → K} {v₀ : Data n p m K} {z : Fin d → K}
  {u : Kernel N s w H G} {V : Wire} {ξ : V K}

namespace Kernel

omit [DecidableEq I] [DecidableEq J] in
theorem Done.panel {A : Matrix I J K} {p : Code V (Mat I J)} {j : ℕ}
    (hp : u.Done g b ξ p A j) (hi : Fintype.card Y ≤ N) (hj : Fintype.card Z ≤ N) :
    u.Done g b ξ (Scheme.cut Y Z p) (A.submatrix ((↑) : Y → I) ((↑) : Z → J)) (j+1) :=
  hp.take hi hj

end Kernel

namespace Advance
open Large.Batch.Tuning

def motion (u : Kernel N s w H G) (W : Finset (Line m)) (I J : Type) :
    Code (Input m I J) (Mat W W) :=
  u.resolvent (Scheme.cut W W (pole m I J)) (Scheme.cut W W (scalesOf .snd))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem motion_ok (u : Kernel N s w H G) (hd : D.Small g b)
    (hx : Stage.Bounded g b x) (hb : 2 ≤ b)
    (hm : Fintype.card (Line m) ≤ N) (hw : Fintype.card W ≤ s)
    (hr : regular D.C (scales x)) (hs : Supported W (scales x)) :
    u.Done g b (D.data,x) (motion u W I J) (sectionM (D.movement x) W) 10 := by
  have hw' := hw.trans u.small
  let ξ : Input m I J K := (D.data,x)
  have hc : u.Done g b ξ (pole m I J) D.C 0 := Kernel.Done.start u ⟨rfl,le_rfl,le_rfl⟩ hd.2.1
  have ht : Meets ((Code.snd : Code (Input m I J) _).run (height g) ξ) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ := hc.panel hw' hw'
  have h₂ := (u.scales ht hx hb hm).panel hw' hw'
  rw [← section_eq] at h₁ h₂
  exact Kernel.resolvent_ok h₁ h₂ hw (section_resolves hs (of_regular hr))

variable [Online.Address I] [Online.Address J]

def update (u : Kernel N s w H G) (W : Finset (Line m)) (Y : Finset I) (Z : Finset J) :
    Code (Input m I J) (Original m I J) :=
  let l := left m I J
  let c := pole m I J
  let r := right m I J
  let a := motion u W I J
  let m₀ := u.act W l a r
  let q := u.pinv (Scheme.cut Y Z m₀)
  let l₀ := Scheme.plus l (u.act W l a c)
  let c₀ := Scheme.plus c (u.act W c a c)
  let r₀ := Scheme.plus r (u.act W c a r)
  .pair (Scheme.minus l₀ (u.pull Y Z m₀ q l₀))
    (.pair (Scheme.minus c₀ (u.pull Y Z r₀ q l₀))
      (Scheme.minus r₀ (u.pull Y Z r₀ q m₀)))

set_option maxHeartbeats 500000 in
theorem update_ok (u : Kernel N s w H G) (hd : D.Small g b)
    (hx : Stage.Bounded g b x) (hb : 2 ≤ b)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N)
    (hm : Fintype.card (Line m) ≤ N) (hw : Fintype.card W ≤ s)
    (hy : Fintype.card Y ≤ s) (hz : Fintype.card Z ≤ s)
    (hr : regular D.C (scales x)) (hs : Supported W (scales x))
    (hp : Panel D W Y Z) :
    ∃ e Q, Elim.Pivot (D.value x) e Q ∧
      Meets ((update u W Y Z).run (height g) (D.data,x)) (current D x Q).data
        (198*w) (roof N H G b 66) := by
  let ξ : Input m I J K := (D.data,x)
  have hl : u.Done g b ξ (left m I J) D.L 0 := Kernel.Done.start u ⟨rfl,le_rfl,le_rfl⟩ hd.1
  have hc : u.Done g b ξ (pole m I J) D.C 0 := Kernel.Done.start u ⟨rfl,le_rfl,le_rfl⟩ hd.2.1
  have hR : u.Done g b ξ (right m I J) D.R 0 := Kernel.Done.start u ⟨rfl,le_rfl,le_rfl⟩ hd.2.2
  have ht := motion_ok u hd hx hb hm hw hr hs
  have hu : Supported W (D.movement x) := hs.res (of_regular hr)
  have hM := Kernel.act_ok hl ht hR hu hi hj hw
  have hY := hM.panel (hy.trans u.small) (hz.trans u.small)
  rw [← window_eq] at hY
  obtain ⟨e,Q,hq,hQ⟩ := hY.pivot hy hz
  have hL₀ := hl.add (Kernel.act_ok hl ht hc hu hi hm hw) hi hm
  have hC₀ := hc.add (Kernel.act_ok hc ht hc hu hm hm hw) hm hm
  have hR₀ := hR.add (Kernel.act_ok hc ht hR hu hm hj hw) hm hj
  have hL := hL₀.sub (Kernel.pull_ok hM hq hL₀ hi hm hy hz) hi hm
  have hC := hC₀.sub (Kernel.pull_ok hR₀ hq hL₀ hm hm hy hz) hm hm
  have hR' := hR₀.sub (Kernel.pull_ok hR₀ hq hM hm hj hy hz) hm hj
  have a₁ := (hL.atMost (by decide : 65 ≤ 66)).expr
  have a₂ := (hC.atMost (by decide : 66 ≤ 66)).expr
  have a₃ := (hR'.atMost (by decide : 65 ≤ 66)).expr
  refine ⟨e,_,hp.pivot hu hQ,?_⟩
  exact (pair_meets a₁.1 (pair_meets a₂.1 a₃.1)).weaken
    (by omega) (max_le le_rfl (max_le le_rfl le_rfl))

end Advance
end Rank2.PivotLocal
