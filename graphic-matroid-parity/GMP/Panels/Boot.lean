import GMP.Panels.Enrolled
import GMP.Panels.CutStart
import GMP.Panels.SweepPass
import GMP.Shell.Setup

/-!
# Initializing all state owned by one sweep

The layout builder has already assembled the sibling lists, the
closure lists, the central schedule and the direct decorations. The
work here is independent of the numerical service.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Ancestry Colors Dispatch Stack

abbrev Attachments := (Labels × Buffer) × Siblings × Groups
abbrev Draft := (Policy × ℕ) × Charts × Bundle
abbrev Reserved := (Policy × Attachments) × Array Bool × Store
abbrev Installed := (Aux × Store) × Labels × Buffer

def attach (z : Draft) : Run (Reserved × Cuts.Setup.Startup) :=
  let r := frame Seed.enroll ((z.1,z.2.1,z.2.2.1.2,z.2.2.2),z.2.2.1.1)
  let h := r.1.1
  let kept : Reserved := ((h.1.1,h.2.2),r.1.2.2)
  ((kept,(h.2.1.1,h.1.2),r.1.2.1,h.2.1.2),r.2)

def install (z : Reserved × Cuts.Inverse.Data × Timing) : Run Installed :=
  Cost.bind (Cost.size z.2.1.2) fun count =>
  let r := extend (z,count) count vacant
  let d := r.1.1.1.1
  let fixed := d.1.2
  let log : Log := ((d.1.1,r.1.2),fixed.2.2,r.1.1.1.2.1.2)
  let book : Book := ((r.1.1.1.2.1.1,fixed.2.1.1),fixed.2.1.2,d.2.1)
  (((((log,r.1.1.1.2.2),book),d.2.2),fixed.1),r.2)

def boot (z : Draft) : Run Installed :=
  Cost.bind (attach z) fun t =>
  Cost.bind (frame Cuts.Setup.build t) install

theorem attach_checked : Checked Bit attach := by
  certify_cost [Checked.frame (W := (Policy × ℕ) × Charts × Attachments) Seed.enroll_checked]

theorem install_checked : Checked Bit install := by certify_cost

theorem boot_checked : Checked Bit boot := by
  certify_cost [attach_checked,Checked.frame (W := Reserved) Cuts.Setup.build_checked,
    install_checked]

def binder (p : Policy) (r : Array RawAt) (b : Bundle) : Log :=
  ((p,Array.replicate r.size vacant),b.2.2,r)

def opened (b : Bundle) (flags : Array Bool) : Book :=
  ((b.1.1,b.2.1.1),b.2.1.2,flags)

variable {p : Policy} {a : Array CutAt} {L n : ℕ} {r : Array RawAt}
  {w : Front (Fin n)} {b : Bundle}

theorem boot_spec (p : Policy) (seed : Seed.Fits b.1.1 w)
    (height : Cuts.Setup.Valid a L) (units : Cuts.Inverse.Input (b.1.1,r) n L) :
    ∃ flags store t paid, boot ((p,L),(a,r),b) =
        (((((binder p r b,t),opened b flags),store),b.1.2),paid) ∧
      Rep w store ∧ (∀ i : Fin n, allowed (opened b flags).2 i.val = w.keep i) ∧
      (∃ G : Cuts.Scheme height.forest, ∃ f : Cuts.Map n,
        Cuts.Setup.Started height (b.1.1,r) G f t) ∧
      paid ≤ 130+45*n+163*a.size+28*L+14*r.size := by
  obtain ⟨flags,store,cost,e,rep,active,pay⟩ := Seed.enroll_spec seed
  obtain ⟨same,cal,bound⟩ := Cuts.Setup.build_spec height units
  let ready := Cuts.Setup.build ((a,L),b.1.1,r)
  refine ⟨flags,store,ready.1.2,cost+(ready.2+(1+(1+3*r.size)+1)+1)+1,?_,
    rep,active,cal,?_⟩
  · simp only [boot,attach,Cost.bind,frame,e,install,same,Cost.size,extend,alloc,
      ready,binder,opened]
  · change ready.2 ≤ _ at bound
    dsimp only at bound
    omega

end GMP.Panels.Commit
