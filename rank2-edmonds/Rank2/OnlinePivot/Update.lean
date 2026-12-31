import Rank2.OnlinePivot.Kernel
import Rank2.OnlinePivot.Span
import Rank2.PivotLocal.Board

/-! Compose the two spanning sweeps, the restricted pivot, and the
three matrix updates. No selected order is taken from a proof object. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlinePivot
open Large Online Online.Batch PivotLocal Large.Batch.Tuning

variable {s v w H G H' m n p d : ℕ}
  {u : Kernel (s*s) s w H G} {k : Rig s v w H G H'}

local macro "pivot_fee" : tactic => `(tactic| (apply of_decide_eq_true; rfl))

@[macro_inline] def updateEC (f : KernelEC u)
    (W : Finset (Line m)) (Y : Finset (Fin n)) (Z : Finset (Fin p)) :
    EC (Advance.update u W Y Z) 1024 2048 := by
  let l : EC (left m (Fin n) (Fin p)) 1024 16 := by emit_ec
  let c : EC (pole m (Fin n) (Fin p)) 1024 16 := by emit_ec
  let r : EC (right m (Fin n) (Fin p)) 1024 16 := by emit_ec
  let a := f.motion W (Fin n) (Fin p)
  let t := f.act l a r (by pivot_fee)
  let q := f.pinv (SchemeEC.cut Y Z t) (by pivot_fee)
  let l₀ := SchemeEC.plus l (f.act l a c (by pivot_fee)) (by pivot_fee)
  let c₀ := SchemeEC.plus c (f.act c a c (by pivot_fee)) (by pivot_fee)
  let r₀ := SchemeEC.plus r (f.act c a r (by pivot_fee)) (by pivot_fee)
  let l₁ := SchemeEC.minus l₀ (f.pull t q l₀ (by pivot_fee)) (by pivot_fee)
  let c₁ := SchemeEC.minus c₀ (f.pull r₀ q l₀ (by pivot_fee)) (by pivot_fee)
  let r₁ := SchemeEC.minus r₀ (f.pull r₀ q t (by pivot_fee)) (by pivot_fee)
  exact (l₁.pair (c₁.pair r₁)).mono le_rfl (by pivot_fee)

structure Engine (s : ℕ) where
  w : ℕ
  H : ℕ
  G : ℕ
  u : Kernel (s*s) s w H G

@[noinline,nospecialize] def engineUpdate (g : Guard (Engine s))
    (f : KernelEC g.spec.u) (W : Finset (Line m)) (Y : Finset (Fin n)) (Z : Finset (Fin p)) :
    EC (Advance.update g.spec.u W Y Z) 1024 2048 :=
  updateEC f W Y Z

@[macro_inline] def fastUpdate (f : KernelEC u)
    (W : Finset (Line m)) (Y : Finset (Fin n)) (Z : Finset (Fin p)) :
    EC (Advance.update u W Y Z) 1024 2048 :=
  Guard.call (P:=fun z : Engine s => KernelEC z.u → EC (Advance.update z.u W Y Z) 1024 2048)
    (fun g e => engineUpdate g e W Y Z) ⟨w,H,G,u⟩ f

structure RigEC (k : Rig s v w H G H') where
  kernel : KernelEC k.engine
  panels : SchemeEC k.panels

namespace RigEC

@[macro_inline] def rows (f : RigEC k) (W : Finset (Line m)) (p : ℕ)
    (hi : Fintype.card (Fin n) ≤ s*s) :
    EF (k.rows W (Fin p) hi) 512 64 := by
  let g : EC ((Kernel.cols W (left m (Fin n) (Fin p))).seq Code.tr) 512 48 := by emit_ec
  exact ((indexedSpan (E:=↥W) f.panels s (by pivot_fee) (by pivot_fee) hi).fixed
    g EC.fst).mono le_rfl (by decide)

@[macro_inline] def cols (f : RigEC k) (W : Finset (Line m)) (n : ℕ)
    (hj : Fintype.card (Fin p) ≤ s*s) :
    EF (k.cols W (Fin n) hj) 512 64 := by
  let g : EC (Kernel.rows W (right m (Fin n) (Fin p))) 512 48 := by emit_ec
  exact ((indexedSpan (E:=↥W) f.panels s (by pivot_fee) (by pivot_fee) hj).fixed
    g EC.fst).mono le_rfl (by decide)

@[macro_inline] def compact (f : RigEC k) (W : Finset (Line m))
    (hi : Fintype.card (Fin n) ≤ s*s) (hj : Fintype.card (Fin p) ≤ s*s) :
    EF (k.compactStep W hi hj) 1024 2200 := by
  unfold Rig.compactStep
  refine EF'.mono (c:=1024) (a:=64+(64+(2048+1)+1)+1) ?_ le_rfl (by decide)
  refine EF'.bind (view:=id) (a:=64) (b:=64+(2048+1)+1)
    (f:=fun Y => (k.cols W (Fin n) hj).bind fun Z =>
      .exec (Advance.update k.engine W Y Z) ())
    ((f.rows W p hi).mono (by decide) le_rfl) ?_
  intro Y
  exact EF'.bind (view:=id) (a:=64) (b:=2048+1)
    (f:=fun Z => .exec (Advance.update k.engine W Y Z) ())
    ((f.cols W n hj).mono (by decide) le_rfl)
    (fun Z => EF.exec (fastUpdate f.kernel W Y Z) ())

/-- Gather tests every one of the two line indices per variable.  This
also covers an eager second dictionary attaching the proofs of membership
to the selected list.  No cardinality of the selected set is evaluated. -/
theorem gather_floor {A : Wire} (p : Line m → Code A Flag) :
    Toll ((Flow.collectAll p).map List.toFinset) (2*m) := by
  have he : 2*m = (ordered (Finset.univ : Finset (Line m))).length := by
    simp only [length_ordered, Finset.card_univ, Line, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_comm _ _
  rw [he, Flow.collectAll, Flow.map]
  intro K _ _ h x D W e z u hz
  exact Toll.bind (f:=fun l : List (Line m) => Flow.ret (A:=A) l.toFinset)
    (Toll.gather p (ordered (Finset.univ : Finset (Line m)))) (fun _ => Toll.ret _)
    h x e z hz

@[macro_inline] def lineIndices {A : Wire} {a : ℕ} {p : Line m → Code A Flag}
    (q : EF ((Flow.collectAll p).map List.toFinset) 1023 a) :
    EF ((Flow.collectAll p).map List.toFinset) 1024 (a+1) where
  run h x := tick (q.run h x) (indexCost (2*m))
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,u,ht,hr,hc⟩ := q.ok h hx
    exact ⟨z,u,ht,hr,hc.indices (Toll.trace (gather_floor p) ht)⟩
  same := fun h g x => (q.same h g x).tick _

@[macro_inline] def refresh (f : RigEC k) (m : ℕ)
    (hi : Fintype.card (Fin n) ≤ s*s) (hj : Fintype.card (Fin p) ≤ s*s) :
    EC (k.refresh m hi hj) 1024 2240 := by
  let t := lineIndices (EF.collectSet (c:=1023) (a:=4)
    (p:=fun i : Line m => Tests.neg (A:=Input m (Fin n) (Fin p)) (.isZero (.atIdx .snd i.1)))
    (fun i => by emit_ec) (by pivot_fee))
  exact (t.bind (f:=fun W => k.compactStep W hi hj)
    (fun W => f.compact W hi hj)).finish.mono le_rfl (by pivot_fee)

@[macro_inline] def increment (f : RigEC k) (d m : ℕ)
    (hi : Fintype.card (Fin n) ≤ s*s) (hj : Fintype.card (Fin p) ≤ s*s) :
    EC (Board.increment k d m hi hj) 1024 2304 := by
  let t : EC (k.refresh m hi hj) 1024 2240 := f.refresh m hi hj
  emit_ec [t]

end RigEC
end Rank2.OnlinePivot
