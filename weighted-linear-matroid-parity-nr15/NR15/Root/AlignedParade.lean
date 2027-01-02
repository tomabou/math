import NR15.Root.SeatBank

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Seat
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Roll NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}


variable {Z Z' : List (Net.Token I F)} {t t' : Net.Token I F}
    {H : PathList I F} {Y₀ : Cards I (PathList I F)} {Y₁ : Real I (PathList I F)}
    {Q₁ : Real I (Gate I F)} {M₁ : Set (I → F)} {l₀ : Section I F} {U₁ : List I}

variable {x : Desk} {y : Rows I F} {q₀ : Bool × ℤ}
local notation "venue" => rack x y q₀
local notation "posts" => Ico 2 (Prod.fst x)

variable (a₀ : Aligned x y)

variable {L L' : List (Section I F)} {A A' : Block I F}


variable (seat : Seated K owner ρ x y a b l₀)
  (fit : Fitted K owner ρ x y a b L) (rules : OrderedParts K owner n S L ∅)
local notation "block₀" => tokens y a b
local notation "trial₀" => tickets y a b

variable (whole : Fitted K owner ρ x y a x.1 L)
  (full : Fitted K owner ρ x y 2 x.1 L)

include a₀ fit rules

theorem Fitted.parade (cap : b = x.1) :
    ∃ W, Parade venue K owner ρ a S (requests x a b) W := by
  induction fit generalizing S with
  | nil =>
    cases rules
    rw [cap]
    refine ⟨[],?_⟩
    simp only [requests,listing,Nat.sub_self,List.range'_zero,List.reverse_nil,List.map_nil]
    exact .done
  | @cons a b c l L z f ih =>
    cases rules with
    | cons v p _ u t q =>
      obtain ⟨W,d⟩ := ih q cap
      obtain ⟨R,h⟩ := z.stall a₀ (q₀:=q₀) v
      have g := Parade.push h t u disjoint_sdiff d
      rw [union_sdiff_of_subset p] at g
      change Parade _ _ _ _ _ _ (requests x b c ++ Net.inquire (tokens y a b) (twin x)) _ at g
      rw [transits,requests_app z.valid.2.1 f.bounds.2.1] at g
      exact ⟨_,g⟩

omit rules
variable {Z₀ : Net.Deck I F} (s₁ : Stars K owner) (fill : Saturated K owner f)
include s₁ fill
theorem Fitted.watch (r : OrderedParts K owner n S L T) (u : T.Nonempty)
    (w₀ : Watch venue K owner ρ f a S Z₀ H) : ∃ A B, Watch venue K owner ρ f b T A B := by
  induction fit generalizing S Z₀ H with
  | nil =>
    cases r
    exact ⟨_,_,w₀⟩
  | @cons a b c l L z t ih =>
    cases r with
    | cons v p k d o q =>
      obtain ⟨R,h⟩ := z.stall a₀ (q₀:=q₀) v
      have a : Watch venue K owner ρ f a (l.axes ∪ (S \ l.axes)) Z₀ H := by
        rw [union_sdiff_of_subset p]
        exact w₀
      exact ih q (watch_next a₀.framed s₁ fill a h o disjoint_sdiff (u.mono q.narrow))

end NR15.Root.Seat
