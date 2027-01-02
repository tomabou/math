import NR15.Root.HollowRebuild

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

/-- One position of the logical two-terminal table. -/
inductive Role (I F : Type)
  | source (i : I)
  | first (S : Finset I) (l : I) (f : I → F) (L : Flag.Sequence I F)
      (u : Flag.Note I F) (N : Flag.Sequence I F)
  | second (S : Finset I) (l m : I)

namespace Role

def area : Role I F → Finset I
  | .source i => {i}
  | .first S .. | .second S .. => S

def zone : Role I F → Finset I
  | .second _ l m => {l,m}
  | q => area q

def pin : Role I F → I
  | .source i => i
  | .first _ l .. => l
  | .second _ _ m => m

def control : Role I F → I → F
  | .first _ _ f .. => f
  | q => axis F (pin q)

def input : Role I F → I → F
  | .source _ => 0
  | .first _ _ _ _ u _ => u.1
  | .second _ l _ => axis F l

def aim : Role I F → Finset I
  | .source _ => ∅
  | .first _ _ _ _ u _ => u.2
  | .second _ l m => {l,m}

def patch (q : Role I F) := if isUnit q then area q else aim q
where
  isUnit : Role I F → Bool
    | .source _ => true
    | _ => false

def region : Role I F → Flag.Section I F
  | .source i => .first {i} i (axis F i)
  | .first S l f .. => .first S l f
  | .second S l _ => .second S l

def Valid (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) : Role I F → Prop
  | .source _ => False
  | .first S l f L u N =>
    Section.Cert K h (.first S l f) ∧ Normal K h S f ρ (L ++ u :: N)
  | .second S l m => UnitStar h l S ∧ m ∈ S ∧ m ≠ l

end Role

end NR15.Root.Hall
