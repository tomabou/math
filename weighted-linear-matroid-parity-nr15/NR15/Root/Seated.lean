import NR15.Root.SeatTyped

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

include seat

theorem Seated.vals (m : i ∈ Ico a b) :
    head x i = a ∧ limit x i = b ∧ arms x i = kind l₀ := by
  simp only [head,limit,arms,seat.dots _ m,and_self]

theorem Seated.via (m : i ∈ Ico a b) : i ∈ posts :=
  mem_Ico.mpr ⟨seat.valid.1.trans (mem_Ico.mp m).1,(mem_Ico.mp m).2.trans_le seat.valid.2.2⟩

theorem Seated.size : b-a+1 = l₀.axes.card := by
  simpa [tickets,listing_len] using seat.type.count

theorem Seated.laws (m : i ∈ Ico a b) : BlockAt x y i := by
  obtain ⟨h,v,j⟩ := seat.vals m
  constructor
  · exact seat.valid.1.trans h.ge
  · rwa [h,v]
  · rw [v]; exact seat.valid.2.2
  · rw [h,v,j]
    exact fun _ u => seat.vals u
  rw [h,v,j]
  intro k u
  obtain ⟨t,d⟩ := seat.type.common (ticket_mem u) (ticket_mem m)
  exact ⟨t,fun r => ⟨d r,seat.pair r _ u _ m⟩⟩

include a₀

theorem Seated.stretch : Stretch venue a b block₀ := by
  obtain ⟨p,q,r⟩ := seat.valid
  refine ⟨p,q,r,?_,?_,?_,?_,?_,?_,?_⟩
  · ext i
    simp [Net.tags,tokens,listing,mem_Ico]
    omega
  · rw [Net.sorted,tokens,List.pairwise_map,listing,List.pairwise_reverse]
    exact List.pairwise_lt_range'
  · intro v m
    have h := (ticket_iff.mp m).1
    exact (floor (seat.via h)).trans (seat.vals h).1
  · intro v m
    have h := (ticket_iff.mp m).1
    exact (auxAt a₀ (seat.via h)).2.1.trans (seat.vals h).1
  · intro v m
    obtain ⟨h,u⟩ := ticket_iff.mp m
    exact (vec (seat.via h)).trans (congrArg (fun z => z.1.1) u)
  · intro v m
    obtain ⟨h,u⟩ := ticket_iff.mp m
    exact (auxAt a₀ (seat.via h)).2.2.1.trans (congrArg (fun z => z.1.2) u)
  intro v m
  obtain ⟨h,u⟩ := ticket_iff.mp m
  exact (real_support (seat.via h)).trans (congrArg Prod.snd u)

end NR15.Root.Seat
