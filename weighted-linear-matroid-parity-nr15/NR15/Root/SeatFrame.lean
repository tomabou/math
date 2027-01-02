import NR15.Root.BlockAt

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

theorem peg_of (m : i ∈ posts) : i ∈ pegs x := mem_union_left _ m
theorem pin_of (m : i ∈ posts) : twin x i ∈ pegs x :=
  mem_union_right _ (mem_image_of_mem _ m)

theorem floor (m : i ∈ posts) : floorAt x i = head x i := by
  rw [floorAt,baseAt,ite_eq_left (mem_Ico.mp m).2]

theorem vec (m : i ∈ posts) : vector x y i = (y i).1.1 := ite_eq_left (transit_iff.mpr m)
theorem real_support (m : i ∈ posts) : support x y i = (y i).2 := ite_eq_left (transit_iff.mpr m)

theorem root_below (m : i ∈ posts) :
    rootAt x i = if arms x i then head x i else i := by
  simp [rootAt,(mem_Ico.mp m).2]

theorem root_above (h : x.1 ≤ i) : rootAt x i = i := by simp [rootAt,h.not_gt]

include a₀

theorem Aligned.ribbon : StripAt venue (Seat.ribbon x) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · intro i
    change tab false (2*x.1) (active x) i = true ↔ i ∈ pegs x
    by_cases m : i < 2*x.1
    · rw [tab_in _ _ m,active_iff a₀]
    rw [tab_out _ _ (not_lt.mp m)]
    exact iff_of_false Bool.false_ne_true (fun q => m (below a₀ q).2)
  · exact fun _ m => tab_in _ _ (below a₀ m).2
  · exact fun _ m => tab_in _ _ (below a₀ m).2
  exact fun _ m => tab_in _ _ (mem_Ico.mp m).2

theorem lamp (m : i ∈ pegs x) : (venue).wire i = lampAt x i :=
  tab_in _ _ (below a₀ m).2

theorem Aligned.foot : Foot venue := by
  refine ⟨fun _ m => (point a₀ m).1,?_⟩
  exact fun _ m => (auxAt a₀ m).2.1.trans (floor m).symm

theorem base_member (m : i ∈ pegs x) :
    baseAt x i ∈ posts ∧ baseAt x i ≤ i := by
  rcases mem_union.mp m with t|t
  · rw [baseAt,ite_eq_left (mem_Ico.mp t).2]
    exact ⟨t,le_rfl⟩
  obtain ⟨k,q,rfl⟩ := mem_image.mp t
  obtain ⟨u,_⟩ := point a₀ q
  rw [baseAt,ite_eq_right u.not_gt]
  have d := (a₀.each _ q).inside (member a₀ q)
  exact ⟨d,(mem_Ico.mp d).2.le.trans u⟩

theorem Aligned.floor : Floored venue := by
  intro i m
  have h := a₀.each _ (base_member a₀ m).1
  have y := h.inside h.start
  exact ⟨y,(Seat.floor y).trans (h.flat _ h.start).1⟩

theorem Aligned.heads (m : i ∈ pegs x) :
    rootAt x i ∈ pegs x ∧ rootAt x (rootAt x i) = rootAt x i ∧ rootAt x i ≤ i ∧
    floorAt x (rootAt x i) = floorAt x i ∧ vector x y (rootAt x i) = vector x y i := by
  by_cases q : i < x.1
  · have u : i ∈ posts := mem_Ico.mpr ⟨(below a₀ m).1,q⟩
    rw [root_below u]
    split
    · rename_i a
      have h := a₀.each _ u
      have l := h.inside h.start
      obtain ⟨d,_,e⟩ := h.flat _ h.start
      rw [root_below l,e,ite_eq_left a,d,Seat.floor l,d,Seat.floor u,vec l,vec u]
      exact ⟨peg_of l,rfl,(mem_Ico.mp h.self).1,rfl,(h.shared _ h.start).1 a⟩
    · rw [root_below u,ite_eq_right ‹_›]
      exact ⟨m,rfl,le_rfl,rfl,rfl⟩
  simp [root_above (not_lt.mp q),m]

theorem Aligned.framed : Framed venue := by
  refine ⟨a₀.base,fun _ m => below a₀ m,fun _ => peg_of,fun _ => pin_of,?_,
    ⟨fun _ m => (a₀.heads m).1,fun _ m => (a₀.heads m).2.1,fun _ m => (a₀.heads m).2.2.1⟩,
    fun _ m => (a₀.heads m).2.2.2,fun _ _ => root_above,?_,?_⟩
  · intro i m
    obtain ⟨v,d⟩ := base_member a₀ m
    have h := a₀.each _ v
    exact ⟨h.low,(mem_Ico.mp (h.inside h.start)).2.le,(mem_Ico.mp h.self).1.trans d⟩
  · simp [rack,support,transitAt]
  simp [rack,support,transitAt]

end NR15.Root.Seat
