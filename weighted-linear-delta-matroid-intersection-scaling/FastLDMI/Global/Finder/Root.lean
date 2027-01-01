import FastLDMI.Global.Finder.Panel
import FastLDMI.Arms.Query

/-! # The physical panel solves the corresponding ordered parity query -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {T I G V K : Type} [Fintype T] [Fintype I] [Fintype G] [Fintype V]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [DecidableEq V] [Field K]
    {F : Chart T I K} {x : Bed (Axes T I) K} {L : Matrix (Axes T I) (Axes T I) K}
    {a : Surface (plant F) All x L} {s : Shelf a.ports K}
    {D d : Finset (Axes T I)} {w : Finset I} {t : Finset T} {goal b n : ℕ}

structure Root (s : Shelf a.ports K) (D : Finset (Axes T I)) : Prop where
  alt : Alt F.mat
  matched : Matched F x.q
  strict : ∀ d, F.tight ∅ d → d = ∅
  exact : ∀ i, (s.valid i).exact (Outputs (plant F) x L id i)
    (cutMask (name x.m) D i)

theorem shown (s : Shelf a.ports K) : a.layout.Exhibits s.flags s.ranking s.panel := by
  refine ⟨s.levels,fun i => (s.valid i).blank_vec,?_,fun _ => Shelf.unused⟩
  exact fun _ => Shelf.active

theorem Root.represent (r : Root s D) :
    a.layout.represent F (cutMask (name x.m) D) s.flags := by
  intro t _ j
  exact adjusted a (singles F t) r.alt (honest r.strict) j (s.valid j) (r.exact j)

theorem Root.layered (r : Root s D) :
    a.layout.Layered F (cutMask (name x.m) D) s.flags s.ranking (a.layout.base s.panel) :=
  (shown s).layered (a.models r.alt r.matched) r.represent s.nonempty

def wire (s : Shelf a.ports K) : Mat (Axes T (Axes T I)) K :=
  s.ranking.toTrack.wire (a.layout.base s.panel)

theorem Root.alt_wire (r : Root s D) : Alt (wire s) := r.layered.alt

theorem Root.neutral (r : Root s D)
    (m : Reg (wire s) (axes ∅ d)) : d = ∅ := r.layered.neutral r.strict m

def resolvedAxes (s : Shelf a.ports K) (d : Finset (Axes T I)) :=
  s.mask (s.ranking.toTrack.top d)

def resolved (s : Shelf a.ports K) (d : Finset (Axes T I)) :=
  (resolvedAxes s d).toRight.toLeft

theorem recover {j : ∀ i, s.Label i} (e : s.ranking.Encoded d j) :
    resolved s d = a.layout.realSupport s.flags j := by
  rw [resolved,resolvedAxes,Shelf.mask,Shelf.decode e]
  rfl

end
end FastLDMI.Global.Finder
