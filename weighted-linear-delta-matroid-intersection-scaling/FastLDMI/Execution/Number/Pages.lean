import FastLDMI.Execution.Number.Setup
import FastLDMI.Global.Raw.Controller

/-! Instantiate the page controller using the computed dimensions and settings. The index transports are equalities of types and do not choose any of the dimensions. -/

namespace FastLDMI.Steps
open Numeric Numeric.Dynamic Global Reduction.Physical Envelope
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] {z : K → Bool} {n x y i m t D : ℕ}

theorem numberShape {d : Dimensions} {s : Margin.Settings}
    (hv : d = dimensions (n,x,y)) (hs : Margin.Chosen d.2.2 D 300 s) :
    Geometry d.2.1 d.1 d.2.2 s.2.1 (label d.2.1 d.1 s.1 hs.bound.mpos) := by
  subst d
  exact shape (labels n x y) hs

variable [DecidableEq K]

/-- Preserve the computed label count in the page type. Only the
public index of the storage interface is transported. -/
def numberBackend (n x y : ℕ) (index : i = labels n x y) (height : 0 < m)
    (p : Bank m i K) : Backend n x y K :=
  let S := Raw.Page m i K
  ⟨m,64,S,height,by decide,
    Eq.mp (congrArg (fun j => Entry.StorageOps m j K S) index) (Raw.storage height p),
    Eq.mp (congrArg (fun j => Entry.ChartEngine m j K S) index) (Raw.machine p)⟩

def loadedPages (P : Program) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ)
    (d : Dimensions) (s : Margin.Settings)
    (hv : d = dimensions (n,x,y)) (hs : Margin.Chosen d.2.2 P.degree 300 s) :
    Backend n x y K :=
  let h := numberShape hv hs
  let e := P.equipment K d.2.1 d.1 d.2.2 s.2.1 _ h
  let p := P.controller h s e
  numberBackend n x y (congrArg Prod.fst hv) h.vertex_pos p

theorem loadedPages_eq (P : Program) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ)
    {d : Dimensions} {s : Margin.Settings}
    (hv : d = dimensions (n,x,y)) (hs : Margin.Chosen d.2.2 P.degree 300 s)
    (he : s = (prepareDims P.degree n x y).out) :
    loadedPages P K n x y d s hv hs = P.pages K n x y := by
  subst d s
  rfl

end
end FastLDMI.Steps
