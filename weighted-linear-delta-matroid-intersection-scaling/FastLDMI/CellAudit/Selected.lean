import FastLDMI.CellAudit.Trials
import FastLDMI.Global.Concrete.Dispatch
import FastLDMI.Global.Concrete.Settings
import FastLDMI.Audit.CallTree.Selected

/-! A rack invariant with a single width, solver, selected procedure and preparatory clock. -/

namespace FastLDMI.CellAudit
open LDMI LDMI.Check Global Global.Cache Numeric Numeric.Dynamic
noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] {m n : ℕ}
  {r : Rig (Fin m) I K n} {c : Marked.Controller (Fin m) I K}
  {p : Finder.Plate.Process (Fin m) I K} {d : Data (Fin m) I}
  {x y : Packet (Fin m) I K} {a : I → ℤ} {q : Cap} {t : ℕ}

structure ValidRack (r : Rig (Fin m) I K n) (p : Finder.Plate.Process (Fin m) I K)
    (c : Marked.Controller (Fin m) I K) (d : Data (Fin m) I) (b : ℕ)
    (q : Rack (Fin m) I K) : Prop where
  boot : ∀ x y k, q.rebuild x y k → Kept r y.2
  watch : ∀ a x y k, q.watch a x y k → Kept r y.2.2
  refresh : ∀ l X G, Kept r G → Kept r (q.update l X G).val
  batch : ∀ a x y k, Kept r x.2.2 → q.batch a x y k →
    Kept r y.2.2 ∧ ∃ j, Audited r p c a d x LDMI.Check.start y j ∧ k = b + (4+j+1)

theorem Linked.rack (h : Linked r p c) (d : Data (Fin m) I) :
    ValidRack r p c d 0 (Concrete.clear (Marked.high c d)) where
  boot := by
    rintro z _ _ ⟨rfl,_⟩
    exact h.boot z
  watch := by
    rintro a x _ _ ⟨rfl,_⟩
    exact h.watch a x
  refresh := fun l X G s => h.refresh s l X
  batch := by
    intro a x y k s u
    simpa only [Nat.zero_add] using h.batch (a:=a) (d:=d) s (t:=k) (y:=y) u

omit [Fintype I] in
theorem ValidRack.prefix {U : Type} (z : Pulse U) (f : U → Rack (Fin m) I K)
    (h : ValidRack r p c d 0 (f z.val)) :
    ValidRack r p c d (z.time+1) (Spiral.staged z f) where
  boot := by
    rintro x y _ ⟨k,b,_⟩
    exact h.boot x y k b
  watch := by
    rintro a x y _ ⟨k,b,_⟩
    exact h.watch a x y k b
  refresh := h.refresh
  batch := by
    rintro a x y _ s ⟨k,b,rfl⟩
    obtain ⟨ok,j,w,e⟩ := h.batch a x y k s b
    exact ⟨ok,j,w,by rw [e,Nat.zero_add]⟩

end
end FastLDMI.CellAudit

/-! The actual marked device uses only the solver compiled for its selected local depth. -/

namespace FastLDMI.CellAudit
open LDMI LDMI.Check Global Global.Cache Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch
open Numeric.Dynamic Global.Spiral Global.Concrete Global.Finder
noncomputable section

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] [DecidableEq K] {m i u N b : ℕ} {data : Label m i}

theorem solver_fixed (g : Hardware) (h : Geometry m i N u data)
    (x : Controls b N m i data.M) :
    (resize x.slots_ok (g.raw K h x)).solver = fun _ => Falcon.solve x.localDepth := by
  have e {T I : Type} {a c : ℕ} (p : a = c) (r : Rig T I K a) :
      (resize p r).solver = r.solver := by subst c; rfl
  rw [e]
  rfl

theorem device (g : Hardware) (v : g.Valid) (h : Geometry m i N u data) (s : Tied.Source K) :
    let z := stamp g.threshold N m i data.M
    let x := z.val
    let r := resize x.slots_ok (g.raw K h x)
    let p := g.root v m i N x.useTies s x.width
    let t : Marked.Handler (Term m i) (Fin i) K :=
      Summit.handler g.kernels (both m i) data.M x.maxDepth h.size.pos
    let c := strip (Marked.control g.kernels t (r.side p))
    ValidRack r p c data (z.time+1) (g.device v h s) := by
  apply ValidRack.prefix _ (g.dispatch v h s)
  exact Linked.rack ⟨rfl,rfl,rfl,rfl⟩ data

end
end FastLDMI.CellAudit

/-! The selected bank at the public dimensions uses the proved device.
This also identifies its search computation and its recursively installed source. -/

namespace FastLDMI.CellAudit
open LDMI LDMI.Check Global Global.Cache Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch
open Numeric.Dynamic Global.Spiral Global.Concrete Global.Finder
noncomputable section

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] [DecidableEq K] {m i u N b : ℕ} {data : Label m i}

open Scaling Reduction.Physical

def Configured (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (d : Rack (Term m i) (Fin i) K) : Prop :=
  let s := Concrete.source v (N:=N) (fun j _ => Concrete.build v K j)
  let z := stamp g.threshold N m i data.M
  let x := z.val
  let r := resize x.slots_ok (g.raw K h x)
  let p := g.root v m i N x.useTies s x.width
  let t : Marked.Handler (Term m i) (Fin i) K :=
    Summit.handler g.kernels (both m i) data.M x.maxDepth h.size.pos
  let c := strip (Marked.control g.kernels t (r.side p))
  (r.solver = fun _ => Falcon.solve x.localDepth) ∧ ValidRack r p c data (z.time+1) d

theorem built (g : Hardware) (v : g.Valid) (h : Geometry m i N u data) :
    Configured g v h (Concrete.build v K N m i u data h).1.upper := by
  rw [Concrete.build,Nat.strongRecOn_eq]
  let s := Concrete.source v (N:=N) (fun j _ => Concrete.build v K j)
  let x := (stamp g.threshold N m i data.M).val
  exact ⟨solver_fixed (K:=K) g h x,device g v h s⟩

theorem selected_bank (g : Hardware) (v : g.Valid) (n x y : ℕ) :
    Configured g v (Global.shape _ (prepareDims_chosen v.positive n x y))
      ((g.program v).selected K n x y).high :=
  built g v _

open Blocking.Tree.BandInput.Swift (Reader)

theorem compiled_bank {ω : Reader} {q : TS2.Plant.Code} {h : q.Valid}
    (a : Settings ω q h) (n x y : ℕ) :
    Configured _ a.property (Global.shape _ (prepareDims_chosen a.property.positive n x y))
      ((compiled a).selected K n x y).high :=
  selected_bank _ a.property n x y

end
end FastLDMI.CellAudit
