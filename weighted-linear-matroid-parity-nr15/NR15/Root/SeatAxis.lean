import NR15.Root.AlignedParade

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

open Schur
variable (s₁ : Stars K owner) (fill : Saturated K owner f)

include s₁
theorem Typed.on (u : l₀.Cert K owner) (z : Typed K owner ρ l₀ A)
    {p : Item I (Gate I F)} (m : p ∈ A) :
    On l₀.axes p.1.1 ∧ On l₀.axes p.1.2 := by
  cases z with
  | @lower S f i W h _ _ _ =>
    obtain ⟨a,d,rfl⟩ := List.mem_map.mp m
    refine ⟨?_,u.2.1.on⟩
    intro j n
    have q := (h.complete (g:=axis F j) s₁).mpr (by
      intro X v t
      obtain ⟨x,r,w⟩ := t.ray (flat_choice s₁ v.2.1 v.2.2)
      rw [axis_dot] at w
      exact w (r.rad.1 _ fun y => n (v.1 y))) a d
    rw [axis_dot] at q
    exact q
  | star v =>
    obtain ⟨k,d,rfl⟩ := List.mem_map.mp m
    exact ⟨on_axis v.star.mem,on_axis ((v.all k).mp d).1⟩

include fit
theorem Fitted.on (r : OrderedParts K owner n S L T)
    (m : i ∈ Ico a b) :
    On (S \ T) (y i).1.1 ∧ On (S \ T) (y i).1.2 := by
  induction fit generalizing S with
  | nil => simp at m
  | @cons a b c l L z t ih =>
    cases r with
    | cons v p _ _ _ q =>
      obtain ⟨h,d⟩ := mem_Ico.mp m
      by_cases k : i < b
      · have x := z.type.on s₁ v (ticket_mem (mem_Ico.mpr ⟨h,k⟩))
        have e : l.axes ⊆ S \ T :=
          fun _ v => mem_sdiff.mpr ⟨p v,fun m => (mem_sdiff.mp (q.narrow m)).2 v⟩
        exact ⟨x.1.mono e,x.2.mono e⟩
      have x := ih q (mem_Ico.mpr ⟨not_lt.mp k,d⟩)
      have e : (S \ l.axes) \ T ⊆ S \ T := sdiff_subset_sdiff sdiff_subset (Subset.refl _)
      exact ⟨x.1.mono e,x.2.mono e⟩

end NR15.Root.Seat
