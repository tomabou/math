import NR15.Root.Windowed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable {B₁ B₂ B₃ : Finset I} {P₀ : Net.Plan} {D₁ : Stages I F}
    {j₀ : I} {Y₀ : Sequence I F}
open Matrix Module

open NR15.DP
variable {A₁ : Columns F} {P₂ : Finset ℕ} {D₂ : ℕ → I → F}

variable {W₀ : Stages I F} {h₀ : Finset ℕ}
    {X₀ : List (Net.Token I F)} {Z₂ : Net.Deck I F}
    {u₂ : ℕ → ℕ}


variable {ids : DNS.Stack} {W₁ : DNS.Book} {E₁ : Mem DNS.Stack}

variable {pre : Leads F}

local notation "tokens" => Sheet.sequence x w v η L
local notation "pack₀" => dropoff B history order J.length g₁ o₀ r₁ L₀ pre E₁
local notation "nfull" => Fintype.card I
local notation "deep" => darkQuota χ G₀
local notation "nblack" => Spine.dark χ univ

open NR15.Root.Index (Schema Itinerary)
variable {σ τ : Schema}


variable {s₂ : I → ℕ}
    {c₁ c₂ : ℕ} {A₁' : Index.Archive F}
local notation "seats" => chair order o₀ e₀

/-- All initial values read by the board traversal and final compilation. -/
abbrev LoomKit (F : Type) :=
  ((Cable × ℕ) × Index.Quest F) × (DNS.Stack × Mem ℕ) × (Mem ℕ × Grid F) × Leads F × Mem DNS.Stack

def assembled (b : LoomKit F) (s : Index.Archive F) : Pack F :=
  (b.1.1,(Index.free b.1.2.2.1.1,Index.free s.1.1,Index.tagsOf s.1.1),s.1.2.2)

def publishOrder (y : LoomKit F × Index.Archive F) : Drop F :=
  let p := y.1.1.2.1
  (((assembled y.1 y.2,y.2.2,p.1.2),p.2.1.1+p.2.1.2),y.1.2)

def issue (F : Type) [Field F] [DecidableEq F] : Job F (LoomKit F) (Package F) :=
  ((Index.tour F).along (fun y => y.1.2) (by circuit)).seq <|
    (Job.step publishOrder (by circuit)).seq (sendJob F)

def dispatch (p : Cable) (a : ℕ) (s : Index.Quest F) (g : DNS.Stack) (o r : Mem ℕ)
    (L : Grid F) (prior : Leads F) (E : Mem DNS.Stack) : LoomKit F :=
  (((p,a),s),(g,o),(r,L),prior,E)

structure InitialColors (X D : Finset ℕ) (x : Sheet F) (v : ℕ → I → F)
    (p : Cable) (a : ℕ) (line : ℕ → Bool × ℤ) (shade : I → Bool × ℤ) : Prop where
  paint : Paints X D x v line (terms p) shade
  line_ink : ∀ k ∈ normal X, (line k).1 = x.paint k
  bounded : ∀ i ∈ x.named ∪ D, (p i).1 < a

variable {A₀' : Index.Archive F} {mask : Mem Bool} {α β : Index.World}
local notation "board" => Index.depart n mask order J₁.length J₂.length τ A₀'
local notation "kit" => dispatch P a board g₁ o₀ r₁ L₀ pre E₁
local notation "packet" => assembled kit A₁'

theorem assemble (s : InitialColors X D x v P a line shade) (i : Issued X D x)
    (d : A₀'.1.2.2.1 = 0) (m : Index.More A₀'.1.2.2 A₁'.1.2.2 L)
    (u : Index.Active n X D σ h x α A₀'.1 c) (t : Index.Active n X D τ h w β A₁'.1 c₁)
    (z : Course X D x (J₁++J₂) w L) :
    Fabric X D x w v L packet line shade ∧ Quoted packet L := by
  have f (k) (b : k < L.length) : Index.ShowsHint (sheet packet k) L[k] := by
    have j := m.showAt k b
    rw [d,zero_add] at j
    exact j
  refine ⟨⟨⟨i,z.script.grow,z.done,s.paint,s.line_ink,s.bounded⟩,u.stock.free,t.stock.free,
    t.stock.tags,?_,fun k l => (f k l).1,z.script.logs⟩,fun k l => (f k l).2⟩
  exact m.length.trans (by rw [d,zero_add])

end NR15.Root.Loom
