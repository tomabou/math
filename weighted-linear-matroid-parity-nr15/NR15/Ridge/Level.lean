import NR15.Ridge.Shelves

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ridge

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
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

theorem aligned (r : Stacked A z P) (v : ∀ i, TrueDepth (piles n z i)) :
    Aligned (deck n z) := by
  have e : currentPin n z = Wedge.home A := (Phys.printed r.root.data).1
  unfold deck
  rw [e]
  let a : Deck F n := ⟨Wedge.home A,piles n z⟩
  have l (i : Fin n) (d) (h : d ≤ high a i) :
      A.ofAxis (tip a d i) = A.ofAxis i ∧ d ≤ high a (tip a d i) ∧
      tip a d (tip a d i) = tip a d i ∧ (d < high a i → coeff a d (tip a d i) = 0) := by
    obtain ⟨b,j,o,c⟩ := shelf (r.saved (A.ofAxis i)) (fun l _ => v l) (i:=i) rfl h
    refine ⟨b,j,?_,fun t => (c t).2⟩
    have m : A.ofAxis (tip a d i) = A.ofAxis i := b
    change head (A.hub (A.ofAxis (tip a d i))) _ _ d = _
    rw [m]
    exact o
  exact ⟨fun i d w => (l i d w).2.1,fun i d w => (l i d w).2.2.1,
    fun i d w => congrArg A.hub (l i d w).1,
    fun i d w => (l i d w.le).2.2.2 w⟩

theorem Aligned.fixed (g : Aligned a) (i : Fin n) : a.pin (a.pin i) = a.pin i :=
  g.center i 0 (Nat.zero_le _)

theorem Aligned.agree (g : Aligned a) (h : d ≤ high a i) (w : d ≤ high a j)
    (e : tip a d i = tip a d j) : a.pin i = a.pin j := by
  rw [← g.parent _ _ h,← g.parent _ _ w,e]

theorem self_member (h : d ≤ high a i) : i ∈ zone a d i := ⟨h,rfl⟩

theorem Aligned.member (g : Aligned a) (h : d ≤ high a i) : tip a d i ∈ zone a d i :=
  ⟨g.total _ _ h,g.center _ _ h⟩


end NR15.Ridge
