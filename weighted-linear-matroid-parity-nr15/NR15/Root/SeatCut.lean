import NR15.Root.SeatOrder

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

structure Cut (x : Desk) (lo hi g : ℕ) : Prop where
  low : 2 ≤ lo
  high : hi ≤ x.1
  width : lo+g = hi
  empty : g = 0 → hi = x.1
  hub : ∀ i ∈ Ico lo hi, arms x i = true ∧ head x i = lo ∧ limit x i = hi

variable {lo hi : ℕ} (cut : Cut x lo hi G.card)

include a₀ cut

theorem trim_start (m : i ∈ pegs x) (v : lo ≤ floorAt x i) (l : floorAt x i < hi) :
    floorAt x i = lo := by
  have q : lo ∈ Ico lo hi := mem_Ico.mpr ⟨le_rfl,v.trans_lt l⟩
  obtain ⟨_,h,t⟩ := cut.hub _ q
  have u : lo ∈ posts := mem_Ico.mpr ⟨cut.low,v.trans_lt (l.trans_le cut.high)⟩
  exact (a₀.cuts u m (h.le.trans v) (l.trans_eq t.symm)).trans h

theorem below_end (m : i ∈ posts) (l : i < hi) : limit x i ≤ hi := by
  by_contra! p
  have h := a₀.each i m
  have q := (mem_Ico.mp h.self).1
  by_cases y : lo ≤ i
  · exact p.not_ge (cut.hub i (mem_Ico.mpr ⟨y,l⟩)).2.2.le
  obtain ⟨_,_,d⟩ := cut.hub lo (mem_Ico.mpr ⟨le_rfl,by
    by_contra! m
    have z := cut.width
    have p₀ := cut.empty (by omega)
    have p₁ := h.top
    omega⟩)
  have := cut.width
  have e := (h.flat lo (mem_Ico.mpr ⟨by omega,by omega⟩)).2.1
  omega

theorem twin_left (m : i ∈ posts) (l : i < hi) : 2*x.1-hi ≤ twin x i := by
  have q := below_end a₀ cut m l
  unfold twin slot
  split <;> omega

omit cut in
theorem twin_right (m : i ∈ posts) : twin x i < 2*x.1-i := by
  have h := (mem_Ico.mp (a₀.each i m).self).2
  have g := (mem_Ico.mp m).2
  unfold twin slot
  split <;> omega

theorem pack_shape (cap : x.1 ≤ Fintype.card I + 2) :
    Shape venue G lo hi (requests x hi x.1) (requests x 2 hi) := by
  have low := cut.low
  have high := cut.high
  have g := cut.width
  have mark (u : ℕ × ℕ) (m : u ∈ requests x hi x.1) : u.1 ∈ posts ∧ u.2 = twin x u.1 := by
    obtain ⟨y,d⟩ := request_member m
    exact ⟨mem_Ico.mpr ⟨by have := (mem_Ico.mp y).1; omega,(mem_Ico.mp y).2⟩,d⟩
  have pin (u : ℕ × ℕ) (m : u ∈ requests x 2 hi) : u.1 ∈ posts ∧ u.2 = twin x u.1 := by
    obtain ⟨y,d⟩ := request_member m
    exact ⟨mem_Ico.mpr ⟨(mem_Ico.mp y).1,(mem_Ico.mp y).2.trans_le high⟩,d⟩
  refine ⟨a₀.foot,a₀.located,low,high,fun _ m => trim_start a₀ cut m,cap,?_,?_,?_,mark,pin,?_,?_⟩
  · unfold Loom.quota; omega
  · rw [requests,List.length_map,listing_len,Loom.quota]; omega
  · rw [requests,List.length_map,listing_len]; omega
  · intro u m
    by_cases l : u.1 < lo
    · exact (a₀.heads (peg_of (pin u m).1)).2.2.1.trans l.le
    obtain ⟨a,h,_⟩ := cut.hub _ (mem_Ico.mpr ⟨not_lt.mp l,(mem_Ico.mp (request_member m).1).2⟩)
    change rootAt x u.1 ≤ _
    rw [root_below (pin u m).1,ite_eq_left a,h]
  intro u m v n
  obtain ⟨t,e⟩ := pin _ m
  obtain ⟨q,f⟩ := mark _ n
  rw [e,f]
  refine ⟨(mem_Ico.mp q).2.trans_le (point a₀ t).1,?_⟩
  have h := (mem_Ico.mp (request_member n).1).1
  exact (twin_right a₀ q).trans_le ((Nat.sub_le_sub_left h _).trans
    (twin_left a₀ cut t (mem_Ico.mp (request_member m).1).2))

end NR15.Root.Seat
