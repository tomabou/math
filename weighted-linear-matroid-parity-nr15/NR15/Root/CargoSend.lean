import NR15.Root.CargoQuick

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X p r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {a : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}

abbrev PanelArg (F : Type) := (Desk F × Flag.Label F) × Canvas F

def upperIn (v : Desk F) (l : Flag.Label F) (c : Canvas F)
    (wire : Wires.Flagged F) : Display.First F :=
  ((panel c,book c),((tick c,cap c),v.1.2,l.2.2.1,v.2.1 l.2.2.1),
    (l.1,wire),v.2.2.1,l.2.2.2)

def lowerIn (v : Desk F) (l : Flag.Label F) (c : Canvas F)
    (s : Stack) : Display.Second F :=
  ((panel c,book c),(tick c,cap c),s,l.2.2.1,v.2.1)

def upper (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (PanelArg F) (Canvas F) :=
  ((weave δ J).along Prod.fst (by circuit)).seq <|
    ((Job.fast _ _ quick_attach).along (fun x => ((x.1.1.1,x.1.2),x.2)) (by circuit)).seq <|
    ((Job.fast _ _ quick_first).along
      (fun x => upperIn x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2) (by circuit)).seq <|
    (Job.step (fun x =>
      ((x.1.1.1.2,room (upperIn x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2)),
        x.2,x.1.2)) (by circuit)).seq (Job.fast _ _ quick_nextAt)

def lower (F : Type) [Field F] [DecidableEq F] :
    Job F (PanelArg F) (Canvas F) :=
  ((order F).along (fun x => (x.1.1,x.1.2.1,x.1.2.2.2.1)) (by circuit)).seq <|
    ((Job.fast _ _ quick_second).along
      (fun x => lowerIn x.1.1.1 x.1.1.2 x.1.2 x.2) (by circuit)).seq <|
    (Job.step (fun x => ((x.1.1.2,x.1.2.1),x.2,notes x.1.1.2)) (by circuit)).seq
      (Job.fast _ _ quick_nextAt)

def send (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (PanelArg F) (Canvas F) :=
  Job.toggle (fun x => x.1.2.2.1) (by circuit) (upper δ J) (lower F)

def top (v : Desk F) (l : Flag.Label F) (c : Canvas F) (wire : Wires.Flagged F) :=
  let d := upperIn v l c wire
  nextAt c (Display.room d) (Display.first d) (attach v c wire)

def base (v : Desk F) (l : Flag.Label F) (c : Canvas F) (s : Stack) :=
  nextAt c s.1 (Display.second (lowerIn v l c s)) (notes c)

theorem run_top (p : j₀.2.1 = true) (r : (weave δ J).Runs (v,j₀) wire n)
    (a : pen ((v,c),wire)+1 ≤ n) (b : Display.room (upperIn v j₀ c wire)+1 ≤ n) :
    (send δ J).Runs ((v,j₀),c) (top v j₀ c wire) n := by
  let d := upperIn v j₀ c wire
  let y := attach v c wire
  let k := (((v,j₀),c),wire)
  refine Job.branch_true p ?_
  exact ⟨k,⟨rfl,r⟩,(k,y),⟨rfl,rfl,a⟩,((k,y),Display.first d),⟨rfl,rfl,b⟩,
    ((c,Display.room d),Display.first d,y),⟨rfl,by omega⟩,⟨rfl,b⟩⟩

theorem run_base (p : j₀.2.1 = false) (r : (order F).Runs (v,j₀.1,j₀.2.2.1) s n)
    (b : s.1+1 ≤ n) :
    (send δ J).Runs ((v,j₀),c) (base v j₀ c s) n := by
  let x := lowerIn v j₀ c s
  let k := (((v,j₀),c),s)
  refine Job.branch_false p ?_
  exact ⟨k,⟨rfl,r⟩,(k,Display.second x),⟨rfl,rfl,b⟩,
    ((c,s.1),Display.second x,notes c),⟨rfl,by omega⟩,⟨rfl,b⟩⟩

end NR15.Root.Cargo
