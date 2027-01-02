import NR15.Root.SeatDesk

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

/-- Local laws on each row of the chronological table. -/
structure BlockAt (x : Desk) (y : Rows I F) (i : ℕ) : Prop where
  low : 2 ≤ head x i
  self : i ∈ Ico (head x i) (limit x i)
  top : limit x i ≤ x.1
  flat : ∀ j ∈ Ico (head x i) (limit x i),
    head x j = head x i ∧ limit x j = limit x i ∧ arms x j = arms x i
  shared : ∀ j ∈ Ico (head x i) (limit x i),
    (arms x i = true → (y j).1.1 = (y i).1.1) ∧
    (arms x i = false → (y j).1.2 = (y i).1.2 ∧ outbound x j = outbound x i)

structure Aligned (x : Desk) (y : Rows I F) : Prop where
  base : 2 ≤ x.1
  each : ∀ i ∈ Ico 2 x.1, BlockAt x y i

variable (a₀ : Aligned x y)

theorem BlockAt.inside (b : BlockAt x y i) (m : j ∈ Ico (head x i) (limit x i)) :
    j ∈ posts := mem_Ico.mpr ⟨b.low.trans (mem_Ico.mp m).1,(mem_Ico.mp m).2.trans_le b.top⟩

theorem BlockAt.start (b : BlockAt x y i) :
    head x i ∈ Ico (head x i) (limit x i) :=
  mem_Ico.mpr ⟨le_rfl,(mem_Ico.mp b.self).1.trans_lt (mem_Ico.mp b.self).2⟩

include a₀

theorem point (m : i ∈ posts) :
    x.1 ≤ twin x i ∧ twin x i < 2*x.1 := by
  obtain ⟨l,q⟩ := mem_Ico.mp m
  have h := (mem_Ico.mp (a₀.each i m).self).2
  have t := (a₀.each i m).top
  unfold twin slot
  split <;> omega

theorem member (m : i ∈ posts) :
    back x (twin x i) ∈ Ico (head x i) (limit x i) := by
  obtain ⟨h,t⟩ := mem_Ico.mp (a₀.each _ m).self
  have v := (a₀.each _ m).top
  rw [back,twin,slot,mem_Ico]
  split <;> omega

theorem auxAt (m : i ∈ posts) :
    pinAt x (twin x i) = true ∧ floorAt x (twin x i) = head x i ∧
    vector x y (twin x i) = (y i).1.2 ∧ lampAt x (twin x i) = outbound x i := by
  have v := a₀.each _ m
  have q := member a₀ m
  obtain ⟨e,f,g⟩ := v.flat _ q
  have d : arms x i = true → back x (twin x i) = i := by
    intro z
    obtain ⟨_,l⟩ := mem_Ico.mp m
    rw [back,twin,slot,ite_eq_left z]
    omega
  have u := (point a₀ m).1.not_gt
  have s : pinAt x (twin x i) = true := by
    rw [pinAt,Bool.and_eq_true,transit_iff,decide_eq_true_eq]
    refine ⟨v.inside q,?_⟩
    suffices slot x (back x (twin x i)) = slot x i by exact congrArg (fun v => 2*x.1-v) this
    rw [slot,slot,g,f]
    split
    · exact congrArg Nat.succ (d ‹_›)
    rfl
  have h : transitAt x (twin x i) = false := by simp [transitAt,u]
  rw [floorAt,baseAt,ite_eq_right u,vector,ite_eq_right (by simp [h]),ite_eq_left s,
    lampAt,ite_eq_right u]
  refine ⟨s,e,?_⟩
  cases r : arms x i
  · exact (v.shared _ q).2 r
  rw [d r]
  exact ⟨rfl,rfl⟩

theorem active_iff : active x i = true ↔ i ∈ pegs x := by
  rw [active,Bool.or_eq_true,transit_iff,pegs,mem_union]
  exact or_congr_right
    ⟨fun e => mem_image.mpr ⟨_,transit_iff.mp (Bool.and_eq_true _ _ |>.mp e).1,
      of_decide_eq_true (Bool.and_eq_true _ _ |>.mp e).2⟩,by
      intro h; obtain ⟨j,m,rfl⟩ := mem_image.mp h; exact (auxAt a₀ m).1⟩

theorem below (m : i ∈ pegs x) : 1 < i ∧ i < 2*x.1 := by
  rcases mem_union.mp m with m|m
  · have := mem_Ico.mp m
    omega
  obtain ⟨k,q,rfl⟩ := mem_image.mp m
  exact ⟨a₀.base.trans (point a₀ q).1,(point a₀ q).2⟩

end NR15.Root.Seat
