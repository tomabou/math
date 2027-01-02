import NR15.Root.SeatKeys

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

variable {lo hi : ℕ} {g₁ : Stack} {o : Mem ℕ}

variable (hub : Seated K owner ρ x y lo hi (.second U j₀))
  (arm : Arms owner ρ U j₀ U₁)
  (map₀ : tickets y lo hi = U₁.map (rowArm F j₀))
  (m₁ : Marked e owner χ price a b pre x y)
  (away : j₀ ∉ G) (eq₀ : U = insert j₀ G)
local notation "rec₀" => drum x lo hi
local notation "clk" => times (drum x lo hi) (Prod.fst x-hi)
local notation "tour" => requests x hi (Prod.fst x)
local notation "star₀" => tokens y lo hi

theorem serial {α : Type} {L : List α} (m : i < L.length) :
    L = L.take i ++ L[i] :: L.drop (i+1) := by
  rw [← List.drop_eq_getElem_cons m,List.take_append_drop]

theorem seq_len : (tour).length = x.1-hi := by simp [requests,listing_len]

include hub map₀
theorem tok_length : (star₀).length = U₁.length := by
  rw [tokens,List.length_map,listing_len,arm_length hub map₀]

theorem tok_id (m : i < U₁.length) (v : i < (star₀).length) :
    (star₀)[i] = (rowArm F j₀ U₁[i],hi-1-i) := by
  simp only [tokens,List.getElem_map,listing_get hub.valid.2.1,arm_get hub map₀ m]

include m₁ arm away eq₀
theorem when_ (inj : Function.Injective e) (p : i < U₁.length) :
    clk (e U₁[i]) = (tour).length + i := by
  have u : i < (rec₀).1 := p.trans_eq (arm_length hub map₀).symm
  rw [← clock_get hub map₀ m₁ p,times_at (drum_list hub arm map₀ m₁ away eq₀ inj) u,seq_len]

variable (prot : Protected x y lo hi U)
include a₀ prot
theorem clocked (inj : Function.Injective e) :
    Timed venue j₀ star₀ U₁ G e clk (tour).length := by
  refine ⟨ticket_list.trans map₀,fun _ => peer arm away eq₀,?_⟩
  intro k m
  obtain ⟨i,q,rfl⟩ := List.mem_iff_getElem.mp ((peer arm away eq₀).mp m)
  have h := q.trans_eq (tok_length hub map₀).symm
  refine ⟨(star₀).take i,(star₀)[i],(star₀).drop (i+1),U₁.take i,U₁.drop (i+1),
    serial h,serial q,?_,?_,?_,?_⟩
  · rw [List.map_take,List.map_take,ticket_list,map₀]
  · rw [tok_id hub map₀ q]
  · rw [tok_id hub map₀ q]
    exact arm_key a₀ hub arm map₀ prot q
  rw [List.length_take,min_eq_left h.le,when_ hub arm map₀ m₁ away eq₀ inj q]

omit a₀ prot m₁ in
include s₁ in
theorem clock_cut : Cut x lo hi G.card := by
  obtain ⟨t,z,v⟩ := hub.valid
  have q := (arm_length hub map₀).trans (extent arm away eq₀)
  refine ⟨t,v,by omega,?_,?_⟩
  · intro d
    obtain ⟨k,u,w⟩ := s₁.arms j₀
    rw [arm.star.1] at u w
    have g := (peer arm away eq₀).mpr ((arm.all k).mpr ⟨(arm.star.2 k).mpr u,w⟩)
    exact ((Finset.notMem_empty k) (card_eq_zero.mp d ▸ g)).elim
  intro i m
  obtain ⟨h,g,q⟩ := hub.vals m
  exact ⟨q,h,g⟩

end NR15.Root.Seat
