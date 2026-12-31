import Rank2.OnlineStrips.Delivery
import Rank2.OnlineStrips.Empty

/-! One scan over the pivot keys per group. Its budget depends on
the total number of pivots, never the ambient address span. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

open Frame
variable [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    [Address I] [Address T] [Listing T] [Numbered T] [Ranked T]
    {r : Renovate Y Z e q} {l : Stands A Y e} {y : Bank A I (Line m)}
    {u : Bank A (I ⊕ T) (Line m)}

namespace Delivery
variable (g : Delivery r l y u c b) (j : Ref Z)

@[macro_inline] def owned (i : I ⊕ T) : Bool :=
  zone g.now.physical j.root (g.cols.value i).1

omit [DecidableEq I] [DecidableEq T] [Numbered T] [Ranked T] in
theorem owned_eq :
    (fun i => g.owned j i = true) =
    (fun i => Space.block (Z.forest.set j.idx) (Sum.elim e q i) = true) := by
  funext i
  rw [owned,g.cols.correct,zone,j.part g.now.valid]
  rfl

@[macro_inline] def switch {U J : Type} [Address U] [Fintype U] [Fintype J]
    {p : Flow A (fun _ : Labels U J => Program.Live U J)}
    (d : Range U) (hc : 2 ≤ c) (h : Fintype.card U = 0 → p = tiny A U J)
    (f : 0 < Fintype.card U → FF p c 2) : FF p c 9 where
  run hm x :=
    if he : d.items.isEmpty then
      have ht : Fintype.card U = 0 := by rw [← d.length,List.isEmpty_iff.mp he];rfl
      (tinyEC (A:=A) (J:=J) ht hc).run hm x
    else
      have ht : 0 < Fintype.card U := by
        rw [← d.length]
        exact List.length_pos_of_ne_nil (mt List.isEmpty_iff.mpr he)
      (f ht).run hm x
  ok := by
    intro K _ _ N hm x y hx
    split
    · next he =>
      have ht : Fintype.card U = 0 := by rw [← d.length,List.isEmpty_iff.mp he];rfl
      rw [h ht]
      exact (tinyEC ht hc).ok hm hx
    · next he =>
      have ht : 0 < Fintype.card U := by
        rw [← d.length]
        exact List.length_pos_of_ne_nil (mt List.isEmpty_iff.mpr he)
      exact ((f ht).mono le_rfl (by decide:2 ≤ 9)).ok hm hx
  same := by
    intro K _ _ hm gm x
    split
    · next he =>
      have ht : Fintype.card U = 0 := by rw [← d.length,List.isEmpty_iff.mp he];rfl
      exact (tinyEC ht hc).same hm gm x
    · next he =>
      have ht : 0 < Fintype.card U := by
        rw [← d.length]
        exact List.length_pos_of_ne_nil (mt List.isEmpty_iff.mpr he)
      exact (f ht).same hm gm x

@[macro_inline] def firstPass (D : I ⊕ T → Prop)
    (h : D = fun i => Space.block (Z.forest.set j.idx) (Sum.elim e q i) = true)
    (d : Range (Subtype D)) : FF (piece r l y u j.idx) (turns m c+1) 9 := by
  let d' := Eq.mp (congrArg (fun Y => Range (Subtype Y)) h) d
  exact switch (p:=piece r l y u j.idx) d' (by unfold turns;omega)
    (tiny_update (r.atNode j.idx) (l.readAt (r.source j.idx)).labels
        (l.readAt (r.source j.idx)).view y u) (useOld g j d')

def cost (m n : ℕ) := 9+2*limit (2*m)*(n+1)+1

variable [Listing I]

@[macro_inline] def access (hf : Listing.fee I ≤ 32) (hT : Listing.fee T ≤ 4) :
    FF (piece r l y u j.idx) (turns m c+1) (cost m (Fintype.card (I ⊕ T))) := by
  let t := fun _ : Unit => filterRange (fun i => g.owned j i = true)
  have h₀ := filter_upper (fun i => g.owned j i = true)
    (by change Listing.fee I+Listing.fee T+1 ≤ _;omega) le_rfl
  have hu : (t ()).work ≤ 2*limit (2*m)*(Fintype.card (I ⊕ T)+1)*16384 := by
    apply h₀.trans
    rw [show ∀ (x y : ℕ), 2*x*y*16384 = 32768*x*y by intro x y;ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (limit_mono g.rows))
  exact preload (P:=fun _ => True) t trivial hu rfl
    (fun d _ => firstPass g j _ (owned_eq g j) d)

end Delivery
end Rank2.OnlineStrips
