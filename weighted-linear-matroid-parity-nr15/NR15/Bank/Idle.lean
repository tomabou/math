import NR15.Handoff.Full

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bank

open NR15.Ridge
open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}
open NR15.Crown NR15.Handoff
variable {S E : Set (Fin n)} {g g' : Fin n → Fin n}
  {ξ η : ℕ → Fin n → F} {m₀ : Mem ℕ}


def Quiet (L : List (Stroke F n)) (i : Fin n) :=
  ∀ r ∈ L, r.right.pin i = r.left.pin i ∧ high r.right i = high r.left i

theorem quiet (q₀ : Relates q f l₀ L₁) (w₀ : f i.val = false) : Quiet L₁ i := by
  induction q₀ with
  | nil => simp [Quiet]
  | @cons _ _ _ _ _ _ _ z _ _ w s _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih⟩
    constructor
    · change currentPin n (hopBack z) i = currentPin n z i
      have x₀ := s.hub_off w₀
      unfold Repair.printed at x₀
      simp only [currentPin,x₀]
    change ((hopBack z).2 i.val).2.1 = (z.2 i.val).2.1
    rw [s.pile_off w₀]

theorem Quiet.fixed (q₀ : Quiet L₁ i) (v₀ : Trail a b L₁) :
    b.pin i = a.pin i ∧ high b i = high a i ∧ low b i L₁ = high a i := by
  induction v₀ with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons _ r l _ _ ih =>
    obtain ⟨⟨u,v⟩,w₀⟩ := List.forall_mem_cons.mp q₀
    obtain ⟨e,d,f⟩ := ih w₀
    exact ⟨e.trans u,d.trans v,by rw [low,f,v,min_self]⟩

theorem Quiet.identity (q₀ : Quiet L₁ i) (v₀ : Journey a b L₁ G) (j : Fin n) :
    G i j = (1 : Matrix (Fin n) (Fin n) F) i j := by
  obtain ⟨_,h,l⟩ := q₀.fixed v₀.trail
  have e := v₀.carries (axis F j) i _ (le_of_eq l.symm)
  simpa [atDepth,h,lower,axis,mulVec_single] using e.symm


end NR15.Bank
