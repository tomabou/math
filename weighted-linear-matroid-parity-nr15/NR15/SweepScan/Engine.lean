import NR15.SweepScan.Progress
import NR53.WhileCost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

abbrev Base (F : Type) := Front.Data F × ℕ × Mem ℕ × Lists4 × Mem ℕ
abbrev Box (F : Type) := Base F × Desk F × Window

def header (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) : Base F :=
  (x,h,σ,options x σ,Jump.jumps (keep x σ) x.1.1)

def box (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) (a : Desk F) (c : Window) : Box F :=
  (header x h σ,down x σ a,c)

def result (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) :=
  box x h σ (scanAll x) (endAt x)

def ignite (y : Box F) : Bool := decide (y.2.2.1 < passes y.1.1)
def check (y : Box F) : Bool := decide (here y.2.2 < y.1.1.1.1)

def dispatch (t : Box F) : Issue F × ℕ × Lists4 :=
  let x := t.1.1
  let c := t.2.2
  ((t.1.2.2.1,(x,t.2.1),2+(c.1*x.1.1+here c),here c),t.1.2.1,t.1.2.2.2.1)

theorem sent : dispatch (box x h σ a c) = offered σ h (burn x c.1 (here c) a) := rfl

def warmTest (r : Issue F) := warm r.2.1.1 (unpack r).1.2 r.2.2.2

def drive (t : Box F) :=
  let k := (dispatch t).1
  let c := t.2.2
  if keep t.1.1 t.1.2.2.1 (here c) then forth c else
    if eligible k.2.1.1 (unpack k).1.2 k.2.2.2 then delete c else
      if warmTest k then forth c else (c.1,t.1.2.2.2.2 (here c+1),c.2.2)

theorem driven (p : At seed x h σ a c) : drive (box x h σ a c) = land x σ a c := by
  simp only [drive,sent,offered,warmTest,Fit.unpack_raw (z:=burn x c.1 (here c) a) p.fit p.safe]
  rfl

def roundEnd (t : Box F) : Box F := (t.1,t.2.1,again t.1.1 t.2.2)

theorem fix_check : Fixed F (check (F:=F)) := by circuit
theorem fix_ignite : Fixed F (ignite (F:=F)) := by circuit
theorem fix_dispatch : Fixed F (dispatch (F:=F)) := by circuit
theorem fix_round : Fixed F (roundEnd (F:=F)) := by circuit


end NR15.Rake
