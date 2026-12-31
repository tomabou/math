import Rank2.PivotLocal.Advance
import Rank2.OnlineBatch.Scale
import Rank2.OnlineBatch.Blocks

/-! The thin products and small inverses used by the low-rank update
are specified by their physical dimensions and multiplication plan. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rank2.OnlinePivot
open Large Online Online.Batch Listing PivotLocal

variable {N s w H G c a b d : ℕ}

structure KernelEC (u : Kernel N s w H G) where
  plan : UniformMM.Config
  size : ℕ
  panel : ℕ
  mul_eq : ∀ {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    [Address I] [Address J] [Address T],
    u.mm (I:=I) (J:=J) (S:=T) = Ordinal.product plan size I J T
  solve_eq : ∀ {I J : Type} [Fintype I] [Fintype J] [Address I] [Address J],
    u.solve (I:=I) (J:=J) = Ordinal.inverse Ordinal.block panel I J

namespace KernelEC
variable {u : Kernel N s w H G} {A : Wire}
  {I J T E F : Type} [Fintype I] [Fintype J] [Fintype T] [Fintype E] [Fintype F]
  [Address I] [Address J] [Address T] [Listing I] [Listing J] [Listing T]
  [Address E] [Address F] [Listing E] [Listing F]
  {p : Code A (Mat I J)} {q : Code A (Mat J T)}

@[macro_inline] def mm (f : KernelEC u)
    (hc : 8+fee I+fee J+fee T ≤ c := by decide) :
    EC (u.mm (I:=I) (J:=J) (S:=T)) c 0 := by
  rw [f.mul_eq]
  exact Ordinal.mul f.plan f.size hc

@[macro_inline] def solve (f : KernelEC u)
    (hc : 8+fee I+fee J ≤ c := by decide) :
    EC (u.solve (I:=I) (J:=J)) c 0 := by
  rw [f.solve_eq]
  exact Ordinal.gauss Ordinal.block f.panel hc

@[macro_inline] def times (f : KernelEC u) (e : EC p c a) (t : EC q c b)
    (hc : 8+fee I+fee T+fee J ≤ c := by decide) : EC (u.times p q) c (a+b+2) :=
  (e.pair t).seq (f.mm hc)

@[macro_inline] def pinv (f : KernelEC u) (e : EC p c a)
    (hc : 8+fee I+fee J ≤ c := by decide) : EC (u.pinv p) c (a+3) :=
  (e.seq (f.solve hc)).seq EC.snd

@[macro_inline] def rows (S : Finset I) (e : EC p c a) (hc : fee J+8 ≤ c := by decide) :
    EC (Kernel.rows S p) c (a+3) := by emit_ec [e]

@[macro_inline] def cols (S : Finset J) (e : EC p c a) (hc : fee I+8 ≤ c := by decide) :
    EC (Kernel.cols S p) c (a+fee I+2) := by emit_ec [e]

variable [DecidableEq I] [DecidableEq J]

@[macro_inline] def pull {Y : Finset I} {Z : Finset J}
    {l : Code A (Mat E J)} {r : Code A (Mat I F)} {t : Code A (Mat Z Y)}
    (f : KernelEC u) (el : EC l c a) (et : EC t c b) (er : EC r c d)
    (hc : fee E+fee F+12 ≤ c := by decide) :
    EC (u.pull Y Z l t r) c (a+fee E+2+b+2+(d+3)+2) :=
  f.times (f.times (cols Z el (by omega)) et (by simp only [Auto.feeSet];omega))
    (rows Y er (by omega)) (by simp only [Auto.feeSet];omega)

variable {m : ℕ}

@[macro_inline] def act {W : Finset (Line m)}
    {l : Code A (Mat I (Line m))} {r : Code A (Mat (Line m) J)} {t : Code A (Mat W W)}
    (f : KernelEC u) (el : EC l c a) (et : EC t c b) (er : EC r c d)
    (hc : fee I+fee J+12 ≤ c := by decide) :
    EC (u.act W l t r) c (a+fee I+2+b+2+(d+3)+2) :=
  f.times (f.times (cols W el (by omega)) et (by simp only [Auto.feeSet];omega))
    (rows W er (by omega)) (by simp only [Auto.feeSet];omega)

open Large.Batch.Tuning
@[macro_inline] def motion (f : KernelEC u) (W : Finset (Line m)) (I J : Type) :
    EC (Advance.motion u W I J) 1024 64 := by
  let a : EC (pole m I J) 1024 16 := by emit_ec
  let e := SchemeEC.cut W W a
  let t := SchemeEC.cut W W (SchemeEC.scales (EC.snd (A:=Original m I J)
    (B:=Point m) (c:=1024)))
  let r := SchemeEC.minus (ident (A:=Input m I J) ↥W (c:=1024) (by simp [Auto.feeSet]))
    (f.times e t (by simp [Auto.feeSet])) (by simp [Auto.feeSet])
  exact (f.times t (f.pinv r (by simp [Auto.feeSet])) (by simp [Auto.feeSet])).mono le_rfl
    (by simp [Auto.feeSet])

end KernelEC
end Rank2.OnlinePivot
