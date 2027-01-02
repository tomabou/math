import NR15.Root.SeatStall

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

def folio (x : Desk) (a b : ℕ) :=
  (Ico a b).image (rootAt x) ∪ (Ico a b).image (twin x)

theorem glue (x : Desk) (a b c : ℕ) :
    (folio x a c).card ≤ (folio x a b).card + (folio x b c).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro i m
  simp only [folio,mem_union,mem_image,mem_Ico] at *
  rcases m with ⟨j,⟨k,l⟩,e⟩ | ⟨j,⟨k,l⟩,e⟩
  · exact (lt_or_ge j b).imp (fun h => .inl ⟨j,⟨k,h⟩,e⟩) (fun h => .inl ⟨j,⟨h,l⟩,e⟩)
  exact (lt_or_ge j b).imp (fun h => .inr ⟨j,⟨k,h⟩,e⟩) (fun h => .inr ⟨j,⟨h,l⟩,e⟩)

include seat

theorem Seated.bank : (folio x a b).card ≤ l₀.axes.card := by
  unfold folio
  apply le_trans (card_union_le ..)
  have ub (f : ℕ → ℕ) : ((Ico a b).image f).card ≤ b-a := by
    exact card_image_le.trans_eq (Nat.card_Ico ..)
  rw [← seat.size]
  cases e : kind l₀
  · have k : (Ico a b).image (twin x) ⊆ {2*x.1-b} := by
      intro i m
      obtain ⟨j,t,rfl⟩ := mem_image.mp m
      obtain ⟨_,u,w⟩ := seat.vals t
      simp [twin,slot,u,w,e]
    exact Nat.add_le_add (ub _) ((card_le_card k).trans_eq (card_singleton _))
  have k : (Ico a b).image (rootAt x) ⊆ {a} := by
    intro i m
    obtain ⟨j,t,rfl⟩ := mem_image.mp m
    obtain ⟨u,_,w⟩ := seat.vals t
    rw [root_below (seat.via t),w,e,ite_eq_left rfl,u]
    exact mem_singleton_self _
  rw [Nat.add_comm]
  exact Nat.add_le_add (ub _) ((card_le_card k).trans_eq (card_singleton _))

omit seat
include fit rules

theorem Fitted.bank : (folio x a b).card ≤ S.card ∧ b-a ≤ S.card := by
  induction fit generalizing S with
  | nil => simp [folio]
  | @cons a b c l L z f ih =>
    cases rules with
    | cons _ p _ _ _ q =>
      obtain ⟨s,t⟩ := ih q
      have e := Finset.card_sdiff_add_card_eq_card p
      have u := z.bank
      have h := glue x a b c
      have v := z.size
      omega

omit fit
include full

theorem Fitted.upper : ((venue).pegs.image (venue).root).card ≤ S.card := by
  apply le_trans _ (full.bank rules).1
  apply card_le_card
  intro i m
  obtain ⟨j,u,rfl⟩ := mem_image.mp m
  rcases mem_union.mp u with u|u
  · exact mem_union_left _ (mem_image_of_mem _ u)
  obtain ⟨k,h,rfl⟩ := mem_image.mp u
  change rootAt x (twin x k) ∈ _
  rw [root_above (point full.aligned h).1]
  exact mem_union_right _ (mem_image_of_mem _ h)

end NR15.Root.Seat
