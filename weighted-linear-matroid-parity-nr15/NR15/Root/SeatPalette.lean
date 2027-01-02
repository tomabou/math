import NR15.Root.SeatMarks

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

open Hubs
variable {m₀ : Mem ℕ} {list₁ : Mem ℤ} (store₀ : Stored K owner e χ v₁)
  (valid : TF.Valid K owner f ρ G e χ price (TF.request v₁ f₁ m₀ list₁ a d h))

variable (m₁ : Marked e owner χ price a b pre x y)

include a₀ m₁

theorem Marked.read (q : i ∈ pegs x) : Lights e χ price a b pre ((venue).wire i) ((venue).vec i) := by
  rw [lamp a₀ q]
  change Lights _ _ _ _ _ _ _ (vector x y i)
  rcases mem_union.mp q with v|v
  · rw [lampAt,ite_eq_left (mem_Ico.mp v).2,vec v]
    exact (m₁.each _ v).inside
  obtain ⟨j,u,rfl⟩ := mem_image.mp v
  rw [(auxAt a₀ u).2.2.2,(auxAt a₀ u).2.2.1]
  exact (m₁.each _ u).outside.lights m₁.safe

theorem Marked.painted (z : Hubs.MonoRow (tonesAt χ price) q₀ f)
    (grade : Graded K χ Bool.not) (priced : Graded K price Neg.neg) :
    Painted venue K f χ price b :=
  ⟨z,fun _ _ u => Prod.ext (grade _ _ u) (priced _ _ u),
    fun _ m => (m₁.read a₀ m (q₀:=q₀)).tint,fun _ m => (m₁.read a₀ m (q₀:=q₀)).bound⟩

theorem Marked.reading : Reading pre a b (venue).wire (venue).pegs (venue).vec e χ :=
  ⟨m₁.safe.inc,m₁.safe.guard,fun _ _ _ h _ m => (m₁.read a₀ m (q₀:=q₀)).loads _ _ _ h⟩

theorem Marked.unit : Unitwise venue e := by
  intro j m
  obtain ⟨k,t,d⟩ := (m₁.each _ m).outside.axis
  change ∃ k, ((venue).wire (twin x j)).1 = e k ∧ vector x y (twin x j) = axis F k
  rw [lamp a₀ (pin_of m),(auxAt a₀ m).2.2.2,(auxAt a₀ m).2.2.1,t]
  exact ⟨k,rfl,d⟩

omit a₀ in
theorem Marked.folders : Folders e owner (venue).label (sheets x) := by
  intro i
  change Stack.Lists (tab Stack.zero x.1 (folder x) i) ((Wires.touched owner (support x y i)).image e)
  by_cases q : i ∈ posts
  · rw [tab_in _ _ (mem_Ico.mp q).2,folder,ite_eq_left (transit_iff.mpr q),real_support q]
    exact (m₁.each _ q).print
  have p := mt transit_iff.mp q
  have h : tab Stack.zero x.1 (folder x) i = Stack.zero := by
    by_cases t : i < x.1
    · rw [tab_in _ _ t,folder,ite_eq_right p]
    exact tab_out _ _ (not_lt.mp t)
  rw [h,support,ite_eq_right p]
  simp [Stack.Lists,Stack.zero,RangeCheck.support,Wires.touched]

omit a₀ m₁ in
theorem tone {χ : I → Bool} {price : I → ℤ} (s : ∃ u, Hubs.MonoRow χ u f)
    (q : ∃ u, Hubs.MonoRow price u f) :
    ∃ v, Hubs.MonoRow (tonesAt χ price) v f := by
  obtain ⟨c,t⟩ := s
  obtain ⟨d,u⟩ := q
  exact ⟨(c,d),fun _ m => Prod.ext (t _ m) (u _ m)⟩

end NR15.Root.Seat
