import FastLDMI.PriceHistory
import FastLDMI.Execution.Full.Base

/-! # Numerical settings of the exact public hardware

This proof follows the dimension setup, including the erasure of the
private accounting interface. The certified bank need not be selected
by a runtime choice. Its raw storage and engine agree with the installed
ones by equality of the complete backend. -/

open LDMI Finset
namespace FastLDMI.Audit.Price
open Numeric.Dynamic Scaling Numeric Global Numeric.Entry Numeric.Dispatch Global.Concrete
  Envelope Reduction.Physical

set_option synthInstance.maxSize 2700
set_option maxRecDepth 3700
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [DecidableEq K] {D n x y i m W f : ℕ}
    {q : Global.Bank m i K} {v : Vouchers} {k : Prices} {ε : ℝ}

noncomputable section

abbrev Core (n x y : ℕ) (K : Type) := Global.Bank (rows (labels n x y)) (labels n x y) K

def seat (n x y : ℕ) (q : Core n x y K) : Backend n x y K :=
  Raw.package n x y (Logger.room (labels n x y)) q

structure Appropriate (n x y : ℕ) (q : Core n x y K) : Prop where
  dimension : q.n = 64 * dim n x y
  coverage : ∃ (v : Vouchers) (k : Prices), Covered q v k
  rating : ∃ f, Rate q.data.M q.cut q.scale f

def Certified (P : Program) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n x y : ℕ),
    ∃ q : Core n x y K, P.pages K n x y = seat n x y q ∧ Appropriate n x y q

theorem admissible (a : Arithmetic ε) (d : 0 < D) {z : Kit} {f : ScaleFees} (h : z.Valid f)
    (i : ℕ) {s : Margin.Settings} (c : Margin.Chosen (size i) D 300 s)
    (id : s = parameters (size i) D) :
    let g := Global.shape i c
    let e := z K (rows i) i (size i) s.2.1 _ g
    let q := a.scheduled g D s e
    (∃ (v : Vouchers) (k : Prices), Covered q v k) ∧
      ∃ f, Rate q.data.M q.cut q.scale f := by
  let g := Global.shape i c
  let e := z K (rows i) i (size i) s.2.1 _ g
  have loaded : Installed e f _ (size i) s.2.1 := h K (rows i) i (size i) s.2.1 _ g
  obtain ⟨u,t⟩ := Arithmetic.control (positive i) d
  rw [←id] at u t
  obtain ⟨j,p⟩ := a.cover (D:=D) g loaded u
  have eq : a.scheduled g D s e = a.driver g D e :=
    (congrArg (fun y => a.scheduled g D y e) id).trans (a.schedule g d e)
  dsimp only
  rw [eq]
  refine ⟨⟨_,_,p⟩,slack D (size i),?_⟩
  dsimp only [Arithmetic.driver,Global.Driver.cut]
  exact t

theorem arithmetic (a : Arithmetic ε) (d : 0 < D) {z : Kit} {f : ScaleFees} (h : z.Valid f) :
    Certified (a.program d z) := by
  intro K _ _ n x y
  let c := prepareDims_chosen d n x y
  obtain ⟨u,t⟩ := admissible (K:=K) a d h (labels n x y) c rfl
  exact ⟨_,rfl,rfl,u,t⟩

theorem hardware (x : Hardware) (v : x.Valid) : Certified (x.program v) := by
  obtain ⟨s,rfl⟩ := v
  rw [program_eq]
  unfold Certified
  rw [pages_eq]
  exact arithmetic s.plan.q s.positive (Spiral.kit_valid s.bounds s.positive s.sufficient)

theorem compiled_certified (a : IntegerAlgorithm) : Certified (compiled a) :=
  hardware _ a.property

end
end FastLDMI.Audit.Price
