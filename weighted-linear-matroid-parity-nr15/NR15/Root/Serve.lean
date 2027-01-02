import NR15.Root.PrepareTrial
import NR15.Root.Programmed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Index (Schema)
variable {F : Type} [Field F] [DecidableEq F]
open NR15.Root.Flag.Wires (evaluate write)

abbrev Requisition (F : Type) :=
  (Index.Crate F × (Cable × ℕ) × DNS.Stack × Mem ℕ) ×
    (((ℕ × Mem Bool) × Mem (ℕ × ℕ)) × (ℕ × ℕ) × Schema) × Leads F × Mem DNS.Stack

def requisition (s : Index.Crate F) (P : Cable) (a : ℕ) (g : DNS.Stack) (o : Mem ℕ)
    (n : ℕ) (mask : Mem Bool) (p : Mem (ℕ × ℕ)) (i j : ℕ) (τ : Schema)
    (pre : Leads F) (E : Mem DNS.Stack) : Requisition F :=
  ((s,(P,a),g,o),(((n,mask),p),(i,j),τ),pre,E)

def activate (z : Requisition F × Index.Archive F × Mem ℕ × Grid F) : LoomKit F :=
  ((z.1.1.2.1,z.1.2.1,z.2.1),z.1.1.2.2,z.2.2,z.1.2.2)

def serve (F : Type) [Field F] [DecidableEq F] : Job F (Requisition F) (Package F) :=
  ((Index.stage F).along (fun x => x.1.1) (by circuit)).seq <|
    (Job.step activate (by circuit)).seq (issue F)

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

variable {A₀' : Index.Archive F} {mask : Mem Bool} {α β : Index.World}
local notation "board" => Index.depart n mask order J₁.length J₂.length τ A₀'
local notation "kit" => dispatch P a board g₁ o₀ r₁ L₀ pre E₁
local notation "packet" => assembled kit A₁'

variable (b₀ : Programmed K owner f ρ G₀ e₀ o₀ R V X D v η x p (J₁++J₂) W₀ χ)
    (k₂ : ∀ i ∈ G₀, J₁.length ≤ o₀ (e₀ i))
    (p₀ : Index.Presents order 0 (J₁++J₂))
    (c₀ : InitialColors X D x v P a line (tonesAt χ price))
    (z₀' : Stack.Lists g₁ (G₀.image e₀))
    (d₀ : Cold g₁ o₀)
    (h₁ : Folders e₀ owner η E₁)
    (r₃ : Reading pre b a P (x.named ∪ D) v e₀ χ)
    (m₃ : Windowed X x r₁ L₀)
    (u₀' : Index.Active n X D σ h x α A₀'.1 c)
    (m₁ : Index.Shown D x mask)
    (h₂ : A₀'.1.2.2.1 = 0)
    (p₁ : Itinerary X D σ τ x J₁ J₂)
    (l₁ : x.free + x.lead.card ≤ n)

local notation "limit" => issueCost h n c σ τ (Fintype.card I) (Finset.card (Spine.dark χ univ)) (quota G₀)
  (darkQuota χ G₀) (List.length J₁) (List.length J₂)


variable {st : Index.Intervals} {blue : Mem (Index.Blank F)} {orig : Mem ℕ}
  (equip : Index.Equipment n h X D x σ orig st ids blue)
  (axes₀ : Index.Axes X D σ x blue)
local notation "sketch₀" => Index.shipment h σ (ceiling X) (Sheet.free x) orig st ids blue
local notation "order₀" => requisition sketch₀ P a g₁ o₀ n mask order (List.length J₁) (List.length J₂) τ pre E₁
local notation "invoice" => Index.prepareFee h (Sheet.free x) σ st ids blue +
    issueCost h n 0 σ τ (Fintype.card I) (Finset.card (Spine.dark χ univ)) (quota G₀)
    (darkQuota χ G₀) (List.length J₁) (List.length J₂)

include b₀ k₂ p₀ z₀' c₀ m₁ h₁ r₃ d₀ p₁ l₁ equip axes₀

set_option maxHeartbeats 3200000 in
theorem Programmed.serve :
    ∃ out W q, (Loom.serve F).Runs order₀ out (invoice) ∧
      Tendered K owner f ρ G₀ e₀ χ price b pre W q out := by
  obtain ⟨α,A,r,L,c,l,u,t,h₂',m,v⟩ := equip.prepare axes₀
  obtain ⟨out,W,q,f,d⟩ := b₀.issue k₂ p₀ c₀ z₀' d₀ h₁ r₃ m t m₁ h₂' p₁ l₁
  refine ⟨_,_,_,?_,d⟩
  have x' : l ≤ invoice := by omega
  refine ⟨(order₀,A,r,L),⟨rfl,Job.mono _ u x'⟩,_,⟨rfl,(Job.pos _ u).trans_le x'⟩,
    Job.mono _ f ?_⟩
  unfold issueCost travelCost
  omega

end NR15.Root.Loom
