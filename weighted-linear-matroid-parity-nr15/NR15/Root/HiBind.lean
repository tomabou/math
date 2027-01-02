import NR15.Root.HiSignalGate
import NR15.Root.HiConnect
import NR15.Root.HiPayCourier
import NR15.Crest.Reset

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}

open NR15.Flag.Ordered.Bottom.Pass.Harbor
variable {y : Digit.Frame F} {n r : ℕ} {w : Body F} {mp : Courier.Mix F}

def Linked (n r : ℕ) (x y : Digit.Frame F) (mp : Courier.Mix F) :=
  ∃ G, Logbook.Relay n r (warehouse x) (warehouse y) x.1.2.2.1.2.1 y.1.2.2.1.2.1
    x.1.2.2.1.2.2 y.1.2.2.1.2.2 mp G

def answer (x y : Digit.Frame F) (mp : Courier.Mix F) :=
  Courier.amend (Digit.width x) (Digit.height x) mp (warehouse y).1.1.1.2.2.2

structure Covers (a : Aux.Epoch.Change v.d w.d) (mp : Courier.Mix F) : Prop where
  log : a.log = Logbook.log (Digit.width v.x)
  zero : a.flips = ∅
  valid : a.Valid
  done : ∀ p b Z π, Printed b p a Z π → Shifted a Z π (answer v.x w.x mp π)

theorem linked (e : w.t = v.t) (h : Linked (Digit.width v.x) v.t.pairs v.x w.x mp) :
    ∃ a : Aux.Epoch.Change v.d w.d, Covers a mp := by
  let _ : NeZero v.d.n := v.dim.symm ▸ Crest.width_pos v.marked.stored
  have z : w.d.t.pairs = v.d.t.pairs := by rw [w.stage,v.stage,e]
  have k : Linked v.d.n v.d.t.pairs v.d.x w.d.x mp := by
    rw [v.dim,v.stage,v.frame,w.frame]
    exact h
  obtain ⟨_,u⟩ := k
  obtain ⟨a,g,l,t,f⟩ := Logbook.connect _ _ z u
  refine ⟨a,⟨g.trans (congrArg _ v.dim),l,t,?_⟩⟩
  intro p b Z π y
  have i := f p b Z π y
  unfold dark world dep at i
  rw [v.dim,v.frame,w.frame] at i
  exact i

end Glide
end NR15.Root.High
