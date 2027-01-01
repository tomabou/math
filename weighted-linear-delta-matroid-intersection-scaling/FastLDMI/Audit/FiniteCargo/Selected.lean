import FastLDMI.Audit.FiniteCargo.Device

/-! The high rack at the original public dimensions keeps both finite tables, with one uniform length for the entire run. -/

namespace FastLDMI.FiniteCargo
open LDMI LDMI.Check Global Global.Cache Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch
open Numeric.Dynamic Global.Spiral Global.Concrete Global.Finder
noncomputable section

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] [DecidableEq K] {m i u N b : ℕ} {data : Label m i}

open Scaling Reduction.Physical

theorem built_uniform (g : Hardware) (v : g.Valid) (h : Geometry m i N u data) :
    Uniform (selectedRig g K h) (Concrete.build v K N m i u data h).1.upper := by
  rw [Concrete.build,Nat.strongRecOn_eq]
  let s := Concrete.source v (N:=N) (fun j _ => Concrete.build v K j)
  exact device_uniform g v h s

theorem built (g : Hardware) (v : g.Valid) (h : Geometry m i N u data) :
    ValidRack (selectedRig g K h) (Concrete.build v K N m i u data h).1.upper :=
  (built_uniform g v h).bounded

theorem selected_uniform (g : Hardware) (v : g.Valid) (n x y : ℕ) :
    Uniform (selectedRig g K (Global.shape _ (prepareDims_chosen v.positive n x y)))
      ((g.program v).selected K n x y).high :=
  built_uniform g v _

theorem selected_bank (g : Hardware) (v : g.Valid) (n x y : ℕ) :
    ValidRack (selectedRig g K (Global.shape _ (prepareDims_chosen v.positive n x y)))
      ((g.program v).selected K n x y).high :=
  (selected_uniform g v n x y).bounded

theorem selected_length (g : Hardware) (v : g.Valid) (n x y : ℕ) :
    let r := selectedRig g K (Global.shape _ (prepareDims_chosen v.positive n x y))
    FixedRack r (r.axes.len+1) ((g.program v).selected K n x y).high :=
  (selected_uniform g v n x y).length (width_lower g _)

open Blocking.Tree.BandInput.Swift (Reader)

theorem compiled_bank {ω : Reader} {q : TS2.Plant.Code} {h : q.Valid}
    (a : Settings ω q h) (n x y : ℕ) :
    ValidRack (selectedRig (a.val.fill ω q h) K (Global.shape _ (prepareDims_chosen a.property.positive n x y)))
      ((compiled a).selected K n x y).high :=
  selected_bank _ a.property n x y

theorem compiled_length {ω : Reader} {q : TS2.Plant.Code} {h : q.Valid}
    (a : Settings ω q h) (n x y : ℕ) :
    let r := selectedRig (a.val.fill ω q h) K (Global.shape _ (prepareDims_chosen a.property.positive n x y))
    FixedRack r (r.axes.len+1) ((compiled a).selected K n x y).high :=
  selected_length _ a.property n x y

end
end FastLDMI.FiniteCargo
