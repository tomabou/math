import NR15.Root.Seated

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

theorem pair_exists (d : Arms owner ρ S j₀ U₁) (v : 2 ≤ U₁.length) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j₀ ∧ j ≠ j₀ ∧ i ≠ j := by
  rcases U₁ with _|⟨i,_|⟨j,L⟩⟩
  · simp at v
  · simp at v
  obtain ⟨a,b⟩ := (d.all i).mp (by simp)
  obtain ⟨c,f⟩ := (d.all j).mp (by simp)
  exact ⟨i,a,j,c,b,f,(List.pairwise_cons.mp d.order).1 j (by simp) |>.2⟩

theorem Typed.group (v : Typed K owner ρ l₀ A) :
    (∃ Q, FirstClass K owner ρ l₀ Q A) ∧ PrintedOn l₀.axes A := by
  cases v with
  | lower m l q _ => exact ⟨⟨_,FirstClass.full l _⟩,print_full m q⟩
  | star d => exact ⟨⟨_,FirstClass.unit d⟩,print_unit d⟩

theorem Typed.twins (v : Typed K owner ρ l₀ A) (e : kind l₀ = true)
    (z : 2 ≤ A.length) (t : Z.map Prod.fst = A) :
    ∃ i, Twin owner l₀.axes Z i := by
  cases v with
  | lower => cases e
  | @star S i l d =>
    rw [List.length_map] at z
    refine ⟨i,d.star,pair_exists d z,?_⟩
    intro j m
    have h : j.1 ∈ l.map (rowArm F i) := t ▸ List.mem_map_of_mem m
    obtain ⟨k,_,u⟩ := List.mem_map.mp h
    rw [←u]
    rfl

include a₀ seat

theorem Seated.stall (u : l₀.Cert K owner) :
    ∃ Q, Stall venue K owner ρ a b l₀ Q block₀ := by
  obtain ⟨⟨R,q⟩,p⟩ := seat.type.group
  refine ⟨R,seat.stretch a₀,u,?_,?_,?_⟩
  · rwa [ticket_list]
  · rwa [ticket_list]
  intro t m d
  have h := (ticket_iff.mp m).1
  obtain ⟨x₁,_,x₂⟩ := seat.vals h
  change rootAt x t.2 ≠ t.2 at d
  rw [root_below (seat.via h),x₂,x₁] at d
  split at d
  · rename_i e
    apply seat.type.twins e _ ticket_list
    rw [tickets,List.length_map,listing_len]
    have := mem_Ico.mp h
    omega
  exact (d rfl).elim

omit a₀ seat
include fit

theorem Fitted.bounds : 2 ≤ a ∧ a ≤ b ∧ b ≤ x.1 := by
  induction fit with
  | nil _ v t => exact ⟨v,le_rfl,t⟩
  | cons h _ ih => exact ⟨h.valid.1,h.valid.2.1.trans ih.2.1,ih.2.2⟩

theorem Fitted.laws (u : i ∈ Ico a b) : BlockAt x y i := by
  induction fit with
  | nil => simp at u
  | @cons a b c l L z _ ih =>
    obtain ⟨q,h⟩ := mem_Ico.mp u
    by_cases v : i < b
    · exact z.laws (mem_Ico.mpr ⟨q,v⟩)
    exact ih (mem_Ico.mpr ⟨not_lt.mp v,h⟩)

omit fit in
theorem Fitted.aligned (q : Fitted K owner ρ x y 2 x.1 L) : Aligned x y :=
  ⟨q.bounds.2.1,fun _ => q.laws⟩

end NR15.Root.Seat
