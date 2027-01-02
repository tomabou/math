import NR15.Root.SeatTimed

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

variable (prot : Protected x y lo hi U)

variable {L₁ L₂ : List (Section I F)}
local notation "overview" => requests x lo hi
local notation "earlier" => requests x 2 lo
local notation "rest₀" => requests x 2 hi

include a₀ hub
theorem hub_root (m : t ∈ star₀) : (venue).root t.2 = lo := by
  have q := (ticket_iff.mp m).1
  obtain ⟨y,_,z⟩ := hub.vals q
  change rootAt x t.2 = _
  rw [root_below (hub.via q),z,ite_eq_left (show kind (.second U j₀ : Section I F) = true from rfl),y]

theorem later_pin (m : t ∈ star₀) (h : i ∈ posts) (l : t.2 < i) :
    twin x i < twin x t.2 := by
  have q := (ticket_iff.mp m).1
  have p : arms x t.2 = true := (hub.vals q).2.2
  have u := twin_right a₀ h
  conv_rhs => rw [twin,slot,ite_eq_left p]
  exact u.trans_le (Nat.sub_le_sub_left l _)

include arm map₀ m₁ away eq₀
theorem marked (inj : Function.Injective e) (m : k₀ ∈ G) :
    lo ≤ floorAt x (chair (order x) clk e k₀) ∧
      floorAt x (chair (order x) clk e k₀) < hi ∧ x.1 ≤ chair (order x) clk e k₀ := by
  obtain ⟨j,v,rfl⟩ := List.mem_iff_getElem.mp ((peer arm away eq₀).mp m)
  have q : j < hi-lo := by rwa [arm_length hub map₀]
  obtain ⟨u,r,t⟩ := hub.valid
  let i := hi-1-j
  have h : i ∈ Ico lo hi := mem_Ico.mpr (by unfold i; omega)
  have y : chair (order x) clk e U₁[j] = twin x i := by
    rw [chair,when_ hub arm map₀ m₁ away eq₀ inj v,seq_len,order,tab_in _ _ (by omega)]
    exact congrArg (twin x) (by unfold i; omega)
  rw [y,(auxAt a₀ (hub.via h)).2.1,(hub.vals h).1]
  exact ⟨le_rfl,by omega,(point a₀ (hub.via h)).1⟩

omit a₀ hub arm map₀ m₁ away eq₀
theorem split_fit (u : Fitted K owner ρ x y a b (L₁++L₂)) :
    ∃ c, Fitted K owner ρ x y a c L₁ ∧ Fitted K owner ρ x y c b L₂ := by
  induction L₁ generalizing a with
  | nil => exact ⟨a,.nil _ u.bounds.1 (u.bounds.2.1.trans u.bounds.2.2),u⟩
  | cons k A ih =>
    rw [List.cons_append] at u
    cases u with
    | cons h r =>
      obtain ⟨j,t,p⟩ := ih r
      exact ⟨j,.cons h t,p⟩

theorem split_rules (u : OrderedParts K owner n S (L₁++L₂) T) :
    ∃ X, OrderedParts K owner n S L₁ X ∧ OrderedParts K owner n X L₂ T := by
  induction L₁ generalizing S with
  | nil => exact ⟨S,.nil _,u⟩
  | cons k A ih =>
    rw [List.cons_append] at u
    cases u with
    | cons h p w y l r =>
      obtain ⟨X,z,d⟩ := ih r
      exact ⟨X,.cons h p w y l z,d⟩

include s₁
theorem insulated (d : Fitted K owner ρ x y 2 lo L₁)
    (r : Fitted K owner ρ x y hi x.1 L₂)
    (u : OrderedParts K owner n univ L₁ S)
    (v : OrderedParts K owner n (S \ U) L₂ ∅) (p : U ⊆ S) :
    Protected x y lo hi U := by
  intro i m t k y
  have q := mem_Ico.mp m
  by_cases z : i < lo
  · obtain ⟨h,b⟩ := d.on s₁ u (mem_Ico.mpr ⟨q.1,z⟩)
    have w : k ∉ univ \ S := fun c => (mem_sdiff.mp c).2 (p y)
    exact ⟨h _ w,b _ w⟩
  have l : hi ≤ i := le_of_not_gt (fun h => t (mem_Ico.mpr ⟨not_lt.mp z,h⟩))
  obtain ⟨h,b⟩ := r.on s₁ v (mem_Ico.mpr ⟨l,q.2⟩)
  have w : k ∉ (S \ U) \ ∅ := fun c => (mem_sdiff.mp (mem_sdiff.mp c).1).2 y
  exact ⟨h _ w,b _ w⟩

end NR15.Root.Seat
