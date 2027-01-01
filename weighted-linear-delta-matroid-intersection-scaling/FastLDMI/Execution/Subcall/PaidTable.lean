import FastLDMI.Execution.Subcall.PaidDevice

/-! # Positive steps at arbitrary fields and dimensions -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

open Concrete
variable [Field K] [DecidableEq K] {data : Label m i}
namespace Book

structure Funded {p : Bank m i K} (b : Book p) : Prop where
  upper : b.upper.Funded
  moves : b.moves.Funded

variable {g : Hardware} (v : g.Valid)

theorem mounted_funded (P : Program) (h : Geometry m i N u data)
    (s : Margin.Settings) (r : Finder.Tied.Source K) :
    (mounted v P h s r).Funded :=
  ⟨device_funded g v h r,convoy_funded g.kernels h⟩

theorem reclaim {p q : Bank m i K} (eq : p = q) {e : Book p = Book q}
    {b : Book q} (h : b.Funded) : (e.mpr b).Funded := by
  subst q
  exact h

theorem installed_funded (P : Program) (h : Geometry m i N u data) (s : Margin.Settings) :
    (installed (K:=K) v P h s).Funded := by
  unfold installed
  refine reclaim ?_ (reclaim ?_ (mounted_funded v P h s _))
  · rw [Concrete.build]
  · rw [Nat.strongRecOn_eq]

theorem selected_funded (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    (selected v K n x y).Funded :=
  installed_funded v (g.program v) _ _

open Blocking.Tree.BandInput.Swift (Reader)

theorem compiled_funded {ω : Reader} {q : TS2.Plant.Code} {h : q.Valid} (a : Settings ω q h)
    (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    (compiledBook a K n x y).Funded :=
  selected_funded a.property K n x y

end Book

end
end FastLDMI.Subcalls
