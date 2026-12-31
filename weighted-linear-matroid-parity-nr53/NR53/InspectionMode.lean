import NR53.InspectCheck
import NR53.CellSample

/-! Only a same-root contact starts the two-arm walk. Otherwise
the two projected paths are the answer to this entire search. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Cursor
variable {F : Type} [Field F] [DecidableEq F]

namespace ICase
variable (w : ICase F)

structure Impact where
  x : w.V
  y : w.V
  f : UMP.HI.Fork w.V
  both : w.Match x y
  root : w.same = true
  found : w.s.fork x y = some f

variable {w} {x y : w.V}

theorem Match.test (m : w.Match x y) :
    w.c.model.sameRoot w.s x y = true ↔ w.same = true := by
  rw [m.roots]
  simp [UMP.HI.Config.model,UMP.HI.Config.interface]

theorem Match.success (m : w.Match x y) (h : w.same ≠ true) :
    w.Yields w.result w.stop := by
  have n := mt m.test.mp h
  have z : w.result = .hit w.s w.k x y := by
    simp only [result,Model.inspectOne,m.upperSlot,m.lowerSlot,m.hit,m.sep,Bool.and_self,
      ite_true,ite_eq_right n]
  rw [z]
  refine ⟨⟨?_,w.showing⟩,w.view.same w.s⟩
  change (2*w.k+1,w.left,w.right) = _
  rw [m.paths.1,m.paths.2]
  rfl

theorem impact (p : w.signal = true) (q : w.same = true) : Nonempty w.Impact := by
  obtain ⟨x,y,m⟩ := matched p
  obtain ⟨f,h⟩ := UMP.HI.State.fork_some (m.roots.mp q) (path_ne m.listed.1)
  exact ⟨x,y,f,m,q,h⟩

namespace Impact
variable (v : w.Impact)

theorem step (v : w.Impact) :
    w.result = .done (w.c.merge w.s w.k v.x v.y) := by
  have m := v.both
  simp only [result,Model.inspectOne,m.upperSlot,m.lowerSlot,m.hit,m.sep,Bool.and_self,
    ite_true,m.test.mpr v.root]
  rfl

theorem scan (v : w.Impact) : w.c.MergeScan w.s w.k v.x v.y := by
  have l := w.inspecting
  have m := v.both
  exact ⟨w.high,w.i,w.j,⟨⟨source w.ok,l.fits,l.edge,l.free⟩,l.cursor⟩,
    by unfold high;omega,by have := w.upper;unfold high;omega,w.row,w.col,m.upperSlot,
    m.lowerSlot,m.hit,m.sep,m.test.mpr v.root⟩

abbrev size := countIn w.s v.f
abbrev arms := armsOf ident w.s v.f
abbrev paidResult := wrap (drawFork w.u w.src w.dst v.arms)

theorem reused (ne : v.f.left ≠ v.f.right) :
    w.result = .done (w.c.reuse w.s w.k v.x v.y v.f) := by
  rw [v.step]
  simp only [UMP.HI.Config.merge,v.found,ite_eq_right ne]

theorem inserted {z : w.V} (m : w.c.NewArm w.s v.f z) :
    w.result = .done (w.c.insertArm w.s w.k v.x v.y v.f (w.c.step w.s v.f z)) := by
  rw [v.step]
  simp only [UMP.HI.Config.merge,v.found,ite_eq_left m.same,m.first]

theorem entered (e : v.f.left = v.f.right) :
    ∃ z, w.c.NewArm w.s v.f z := (v.scan.found (setup_bank w.cap) v.found).2 e

theorem new_pay {z : w.V} (m : w.c.NewArm w.s v.f z) :
    Pays w.c w.s w.result.state v.size (w.c.base z) := by
  rw [v.inserted m]
  exact arm_pays (setup_bank w.cap) v.scan v.found m (history w.cap w.ok).2.1

theorem accounted (v : w.Impact) : ∃ b, Pays w.c w.s w.result.state v.size b := by
  by_cases e : v.f.left = v.f.right
  · obtain ⟨z,m⟩ := v.entered e
    exact ⟨_,v.new_pay m⟩
  rw [v.reused e]
  exact ⟨false,reuse_pays (setup_bank w.cap) v.scan v.found⟩

theorem correct (v : w.Impact) : w.Yields w.result v.paidResult := by
  obtain ⟨_,p⟩ := v.accounted
  refine ⟨?_,?_,(step_bound p).1⟩
  · unfold paidResult
    rw [v.both.src_eq,v.both.dst_eq]
    by_cases e : v.f.left = v.f.right
    · obtain ⟨z,m⟩ := v.entered e
      rw [v.inserted m]
      exact wrap_current (w.showing.inserted w.cap w.ok v.scan v.found m)
    · rw [v.reused e]
      exact wrap_current (w.showing.reuse w.cap w.ok v.scan v.found e)
  · rw [v.step]
    exact size_fork

end Impact
end ICase
end NR53.Ordinary.HI
