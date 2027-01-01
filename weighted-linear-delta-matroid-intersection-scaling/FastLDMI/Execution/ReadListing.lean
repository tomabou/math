import FastLDMI.Execution.Decode

/-!
# Reading control parameters and the two menus of rectangular products

Acceptance here checks the literal format. The semantic guarantee about
the program is supplied by the theorem that selects the parameters.
-/

namespace FastLDMI.Global.Concrete.Listing
open Blocking.Tree Blocking.Tree.Tier Blocking.Route.Pipe.Memo.Conveyor.Scalar

def readDuo : Duo → Option Curve.PairSeed
  | (a,b) => do
    let x ← readBlock a
    let y ← readBlock b
    return ⟨x,y⟩

theorem readDuo_duo (x : Curve.PairSeed) : readDuo (duo x) = some x := by
  simp [readDuo,duo,readBlock_block]

def readBundle : Bundle → Option Format.Kit
  | (k,p,l) => do
    if h : 0 < k then
      let s ← readPackage p
      let a ← readArray (3*k+1) readDuo l
      return ⟨k,h,s,a⟩
    else none

theorem readBundle_bundle (x : Format.Kit) : readBundle (bundle x) = some x := by
  rcases x with ⟨k,h,p,l⟩
  simp [readBundle,bundle,h,readPackage_package,readArray_array readDuo_duo]

def readVariant : Variant → Option Wide.Blueprint
  | (k,b,l) => do
    if h : 0 < k then
      let x ← readBundle b
      if e : x.depth = 20*k then
        let t ← readArray (7*k+1) readDuo l
        return ⟨k,h,x,e,t⟩
      else none
    else none

theorem readVariant_variant (x : Wide.Blueprint) :
    readVariant (variant x) = some x := by
  rcases x with ⟨k,h,b,e,l⟩
  simp [readVariant,variant,h,readBundle_bundle,e,readArray_array readDuo_duo]

def readFamily : Family → Option Regular
  | (v,b,f) => do
    let w ← readVariant v
    let k ← readBundle b
    let s ← readBlock f
    return ⟨w,k,s⟩

theorem readFamily_family (p : Regular) : readFamily (family p) = some p := by
  simp [readFamily,family,readVariant_variant,readBundle_bundle,readBlock_block]

def readParameters : Text → Option Parameters
  | (d,t,k,m,o,p) => do
    let a ← readPackage k
    let b ← readDirectory m
    let c ← readFamily o
    let e ← readPackage p
    return ⟨d,t,a,b,c,e⟩

theorem readParameters_parameters (p : Parameters) :
    readParameters (parameters p) = some p := by
  simp [readParameters,parameters,readPackage_package,readDirectory_directory,
    readFamily_family]

/-- The finite source lists of each admissible implementation recover
its entire tuple of numerical controls and multiplication coefficients. -/
theorem read_literal {ω : BandInput.Swift.Reader} {p : TS2.Plant.Code} {v : p.Valid}
    (x : Settings ω p v) : readParameters (literal x) = some x.val :=
  readParameters_parameters x.val

end FastLDMI.Global.Concrete.Listing
