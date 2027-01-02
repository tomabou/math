import NR15.Root.Flourish
import NR15.Root.BlockedSheets
import NR15.Root.SendJob
import NR15.Root.LexScript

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

structure Programmed (K : Matrix I I F) (owner : I → I) (f : I → F) (ρ : I → ℕ)
    (G : Finset I) (e : I → ℕ) (o : Mem ℕ) (R V X D : Finset ℕ)
    (v : ℕ → I → F) (η : ℕ → Finset I) (x : Sheet F) (p : ℕ)
    (J : Net.Plan) (W : Stages I F) (χ : I → Bool) : Prop where
  book : Booking K owner f ρ G e o R V X D v η x p J
  full : Prepared K f W x R V X D v η J
  suite : Suite K owner ρ univ W
  kept : Blocked univ W
  named : x.named.Nonempty
  stars : Spine.Stars K owner
  fill : Saturated K owner f
  pin : ∃q, End univ f q
  heavy : Forested owner G
  grade : Graded K χ Bool.not

structure Accepted (K : Matrix I I F) (owner : I → I) (f : I → F) (ρ : I → ℕ)
    (G : Finset I) (χ : I → Bool) (W : Sequence I F) : Prop where
  normal : Normal K owner univ f ρ W
  flag : LexNormal K owner univ f ρ W
  size : W.length + 1 = Fintype.card I
  independent : LinearIndependent F (emitted W)
  width : ∀ e ∈ W, e.2.card ≤ 2*darkQuota χ G + 4

variable (b₀ : Programmed K owner f ρ G₀ e₀ o₀ R V X D v η x p J W₀ χ)
    (s₀ : Index.Series X D history 0 0 x J w L)

include b₀ s₀

theorem Programmed.accepted : Accepted K owner f ρ G₀ χ tokens := by
  obtain ⟨q,r⟩ := b₀.pin
  have e := s₀.course.script
  have l := b₀.book.venue.cap
  rw [b₀.full.issued.size] at l
  have a := b₀.full.normal e b₀.stars b₀.suite.placement b₀.fill
  have u := b₀.full.length e b₀.stars b₀.suite.placement b₀.fill r b₀.named l
  have d := NR15.Flag.Ordered.TF.free b₀.stars b₀.fill r a u
  exact ⟨a,b₀.full.highest e b₀.stars b₀.suite b₀.fill,u,d,
    fun _ m => hit_width a d m b₀.heavy b₀.grade⟩

theorem Programmed.sized (q : Quoted B L) (a : size B = L.length)
    (h : Folders e₀ owner η E₁) :
    Sizes B E₁ (10 + 4 * deep) := by
  have t := b₀.accepted s₀
  exact q.sizes a h (fun _ m => output_volume b₀.full s₀.course
    (b₀.kept _ (disjoint_empty_left _)) m t.independent t.normal b₀.heavy b₀.grade)

end NR15.Root.Loom
