import NR15.Root.PartCredit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

abbrev Group := ℕ × Stack
abbrev Header (F : Type) := (Seed F × Blocks) × Stack × Mem Stack
abbrev Cursor (F : Type) := (Header F × ℕ) × Mem Bool × Inventory F

def header (v : Seed F) (b : Blocks) : Header F :=
  ((v,b),picked v (source v),buckets (source v) (up v) (source v).1)
def empty (F : Type) [Field F] : Inventory F := (0,fun _ => blankLabel F)
def start (v : Seed F) (b : Blocks) : Cursor F :=
  ((header v b,0),(fun _ => true),empty F)
def onset (x : Cursor F) := x.1.1.1.1
def sections (x : Cursor F) := x.1.1.1.2
def index (x : Cursor F) := x.1.2
def current (x : Cursor F) := (sections x).2 (index x)
def painted (x : Cursor F) := x.1.1.2.1
def patches (x : Cursor F) := x.1.1.2.2
def group (x : Cursor F) := (current x).2
def active (x : Cursor F) := x.2.1
def transcript (x : Cursor F) := x.2.2
def next (x : Cursor F) (q : Mem Bool) (A : Inventory F) : Cursor F :=
  ((x.1.1,index x+1),q,A)
def more (x : Cursor F) (A : Inventory F) : Cursor F :=
  (x.1,active x,A)
def ended (x : Cursor F) := decide ((sections x).1 ≤ index x)
def middle (x : Cursor F) := decide ((current x).1 = 1)

theorem quick_groups : Quick F (fun v : Seed F => (source v).1)
    (fun v => buckets (source v) (up v) (source v).1) :=
  payScan (by circuit) (by circuit)
    (show Fixed F (fun x : (Seed F × ℕ) × Mem Stack =>
      offer x.2 (up x.1.1 ((source x.1.1).2 x.1.2)) ((source x.1.1).2 x.1.2)) by circuit)
    (Quick.unit _) (fun _ => by simp)

def initial (F : Type) [Field F] [DecidableEq F] : Job F (Seed F) (Cursor F) :=
  ((job pay_decompose).along id (by circuit)).seq <|
  ((Job.fast _ _ quick_extract).along (fun x => (source x.1,shade x.1)) (by circuit)).seq <|
  ((Job.fast _ _ quick_groups).along (fun x => x.1.1) (by circuit)).seq <|
  Job.step (fun x => (((x.1.1,x.1.2,x.2),0),(fun _ => true),empty F)) (by circuit)

def direct (F : Type) [Field F] [DecidableEq F] : Job F (Cursor F) (Cursor F) :=
  ((loose_job F).along (fun x => (((onset x,group x),painted x),active x,patches x))
    (by circuit)).seq <|
  ((Job.fast _ _ quick_concat).along (fun x => (transcript x.1,x.2)) (by circuit)).seq <|
  ((Job.fast _ _ quick_remove).along (fun x => (group x.1.1,active x.1.1)) (by circuit)).seq <|
  Job.step (fun x => next x.1.1.1 x.2 x.1.2) (by circuit)

def fork (F : Type) [Field F] [DecidableEq F] : Job F (Cursor F) (Cursor F × Cursor F) :=
  ((Job.fast _ _ quick_remove).along (fun x => (group x,active x)) (by circuit)).seq <|
  ((identify F).along (fun x => (((onset x.1,group x.1),painted x.1),x.2)) (by circuit)).seq <|
  ((m1op F).along (fun x => ((onset x.1.1,group x.1.1),x.2)) (by circuit)).seq <|
  ((Job.fast _ _ quick_concat).along (fun x => (transcript x.1.1.1,x.2.1)) (by circuit)).seq <|
  ((initial F).along (fun x => slide (onset x.1.1.1.1) x.1.2.2) (by circuit)).seq <|
  Job.step (fun x => (next x.1.1.1.1.1 x.1.1.1.1.2 x.1.2,x.2)) (by circuit)

def pop (F : Type) [Field F] [DecidableEq F] : Job F (Cursor F × Inventory F) (Cursor F) :=
  ((Job.fast _ _ quick_concat).along (fun x => (transcript x.1,x.2)) (by circuit)).seq <|
  Job.step (fun x => more x.1.1 x.2) (by circuit)

def engine (F : Type) [Field F] [DecidableEq F] :
    Nest.Processor F (Cursor F) (Inventory F) :=
  ⟨ended,by circuit,middle,by circuit,direct F,fork F,Job.step transcript (by circuit),pop F⟩

end NR15.Root.Partition
