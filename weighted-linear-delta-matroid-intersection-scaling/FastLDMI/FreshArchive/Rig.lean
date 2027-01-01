import FastLDMI.FreshArchive.Cache
import FastLDMI.Global.Cache.Contract

/-! Run each device plan and the three public cache-writing operations. -/

namespace FastLDMI.FreshArchive
open LDMI Global Global.Finder Steps
open scoped Matrix

noncomputable section
variable {V U W R K : Type}

open PressAudit
variable {T I X : Type} {n : ℕ} [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K]

def execute (r : Cache.Rig T I K n) (f : Cache.Chip T I n → Count X) := do
  let z ← charge r.plan
  let d ← charge (Pulse.fst z)
  let t ← charge (Pulse.snd z)
  f (r.machine d t)

omit [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K] in
theorem execute_ok (r : Cache.Rig T I K n)
    {f : Cache.Chip T I n → Count X} {g : Cache.Chip T I n → Pulse X}
    (h : ∀ q, f q = charge (g q)) : execute r f = charge (r.execute g) := by
  unfold execute Cache.Rig.execute
  refine next_ok rfl (fun z => ?_)
  refine next_ok rfl (fun d => ?_)
  exact next_ok rfl (fun t => h (r.machine d t))

def install (r : Cache.Rig T I K n) (s : Arbor.Store (Axes T I) K) (A : Mat (Axes T I) K) := do
  let m ← charge (Summit.pairs r.axes)
  let B ← charge (Pulse.ref (Matrix.of A))
  let x ← execute r fun q => init q r.solver s m B
  charge (Cache.save x)

theorem install_ok (r : Cache.Rig T I K n) (s : Arbor.Store (Axes T I) K) (A : Mat (Axes T I) K) :
    install r s A = charge (r.install s A) := by
  unfold install Cache.Rig.install
  refine next_ok rfl (fun m => ?_)
  refine next_ok rfl (fun B => ?_)
  exact next_ok (execute_ok r (fun q => init_ok q r.solver s m B)) (fun _ => rfl)

def adjust (r : Cache.Rig T I K n) (Y : Arbor.Store (Axes T I) K)
    (mark : Pulse (Finset (Axes T I)))
    (move : Cache.Chip T I n → Finset (Axes T I) → Cache.Shift (Axes T I) (Cache.Aux T I n) K)
    (G : Cargo T I K) := do
  let z ← charge (Cache.take n G)
  marked z (fun _ => charge (Pulse.ref none)) fun x => do
    let t ← charge (Summit.pairs r.axes)
    let D ← charge mark
    let a ← execute r fun q => revise q r.solver Y t t D (move q D) x
    charge (Cache.save a)

theorem adjust_ok (r : Cache.Rig T I K n) (Y : Arbor.Store (Axes T I) K)
    (mark : Pulse (Finset (Axes T I)))
    (move : Cache.Chip T I n → Finset (Axes T I) → Cache.Shift (Axes T I) (Cache.Aux T I n) K)
    (G : Cargo T I K) :
    adjust r Y mark move G = charge (r.adjust Y mark move G) := by
  unfold adjust Cache.Rig.adjust
  refine next_ok rfl (fun z => ?_)
  refine marked_next z (fun _ => rfl) (fun x => ?_)
  refine next_ok rfl (fun t => ?_)
  refine next_ok rfl (fun D => ?_)
  exact next_ok (execute_ok r (fun q => revise_ok q r.solver Y t t D (move q D) x)) (fun _ => rfl)

def pivot (r : Cache.Rig T I K n) (Y : Arbor.Store (Axes T I) K)
    (t : Finset T) (d : Finset I) (G : Cargo T I K) :=
  adjust r Y (Forward.selectedAxes r.axes t d) (fun q D => Cache.replace q r.mm D) G

theorem pivot_ok (r : Cache.Rig T I K n) (Y : Arbor.Store (Axes T I) K)
    (t : Finset T) (d : Finset I) (G : Cargo T I K) :
    pivot r Y t d G = charge (r.next Y t d G) :=
  adjust_ok r Y (Forward.selectedAxes r.axes t d) (fun q D => Cache.replace q r.mm D) G

def update (r : Cache.Rig T I K n) (l : Finset T) (Y : Arbor.Store (Axes T I) K) (G : Cargo T I K) := do
  let z ← charge (r.large l)
  choose z
    (fun _ => adjust r Y (Pulse.mask r.axes fun _ => Pulse.ref false) (fun _ _ => Pulse.ref) G)
    (fun _ => charge (Pulse.ref G))

theorem update_ok (r : Cache.Rig T I K n) (l : Finset T) (Y : Arbor.Store (Axes T I) K)
    (G : Cargo T I K) : update r l Y G = charge (r.update l Y G) := by
  unfold update Cache.Rig.update
  refine next_ok rfl (fun z => ?_)
  refine choose_next z (fun _ => ?_) (fun _ => rfl)
  exact adjust_ok r Y (Pulse.mask r.axes fun _ => Pulse.ref false) (fun _ _ => Pulse.ref) G

end
end FastLDMI.FreshArchive
