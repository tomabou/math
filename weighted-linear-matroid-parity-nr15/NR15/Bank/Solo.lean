import NR15.Bank.Idle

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


def area (r : Middle.Layer F n) : Set (Fin n) := {i | 0 < r.hours i}
def Solo (r : Middle.Layer F n) := ∀ i ∈ area r, ∀ j ∈ area r, r.top i = r.top j

theorem area_top (r : Middle.Layer F n) : Inside (area r) r.top := by
  intro i j h
  exact iff_of_eq (congrArg (fun t => 0 < t) (r.equal i j h))

theorem area_child (r : Middle.Layer F n) : Inside (area r) r.child :=
  fun i j h => area_top r _ _ (r.sub _ _ h)

theorem listed_inside (s₀ : Listed g root z K M) (e : Inside S g) :
    Inside S (currentPin n z) := by
  obtain ⟨_,_,_,_,_,A,_,w,c⟩ := s₀
  rw [w]
  exact fun i j h => e i j (c _ _ ((home_iff A _ _).mp h))

theorem inactive (e : Dawn.Mask r f) (w : Proven f z z' G l₀ L₁ r) (k : i ∉ area r) :
    Quiet L₁ i := quiet w.follows <| Bool.eq_false_iff.mpr fun u => k ((e i).mp u)

theorem localized (e : Dawn.Mask r f) (w : Proven f z z' G l₀ L₁ r)
    (m : Settled r τ z z' v' K G M N) (a₀ : Listed r.child root z K M) :
    Advance (Set.univ) (area r) (currentPin n z) (currentPin n z') G := by
  refine ⟨Set.subset_univ _,listed_inside a₀ (area_child r),
    listed_inside m.level.listed (area_top r),?_,?_,?_⟩
  · exact fun i t => ((inactive e w t).fixed w.moved.trail).1
  · exact fun i t j => (inactive e w t).identity w.moved j
  · exact fun i t j h => (area_top r i j (m.localG i j h)).mp t

theorem displayed (e : Dawn.Mask r f) (w : Solo r)
    (m : Shown (Dawn.label r f z) z' K) (b : (Repair.printed z').1.2 = d) :
    See d (area r) (currentPin n z') K (Repair.printed z').2.2.1 := by
  intro i x j y t k
  have h := m i j (e.pair ((e i).mpr x) (w _ x _ y)) k
  rwa [Front.edge,ite_eq_left (show i.val < (Repair.printed z').1.2 from t.trans_eq b.symm)] at h


end NR15.Bank
