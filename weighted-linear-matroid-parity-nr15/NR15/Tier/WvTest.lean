import NR15.Tier.WvProject
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m b l t : ℕ}
  {x y : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
open Branched.Restitch
set_option maxHeartbeats 1000000

variable {Y Y' : Type} {u : Route F n Y} {v : Route F n Y'} {f : Fin n → F}
  {color : Fin n → Bool} {P : Fin n → ℤ} {c : ℤ}
set_option maxHeartbeats 1200000
open NR15.Radius
variable {f' : Fin n → F} {r : (Fin n → F) → F} {w : Fin n}
variable [NeZero n]


theorem screen_self (s : i ∈ L) : screen L f i = f i := ite_eq_left s

theorem screen_dot (L : Set (Fin n)) (f z : Fin n → F) :
    screen L f ⬝ᵥ z = f ⬝ᵥ screen L z := by
  apply sum_congr rfl
  intro i _
  by_cases d : i ∈ L <;> simp [d,screen]

theorem Track.copy (t : Track u k f r) (s : Sealed u k L)
    (q : RunsTo u color m) (d : k ≤ m) (g : u.basis 0 = LinearMap.id)
    (h : ∀ z i, i ∈ L → u.basis k z i = v.basis l z i) :
    Track v l (screen L f) (r ∘ screen L) := by
  intro z
  rw [Function.comp_apply,← t, s.view q d g,← screen_dot]
  apply sum_congr rfl
  intro i _
  by_cases e : i ∈ L
  · rw [h _ _ e]
  simp [screen,e]

theorem Track.clean (t : Track u k f r) (s : Sealed u k L)
    (q : RunsTo u color m) (d : k ≤ m) (g : u.basis 0 = LinearMap.id)
    (z : ∀ y, r (screen L y) = r y) :
    Track u k (screen L f) r := by
  have a := t.copy s q d g (v:=u) (l:=k) (fun _ _ _ => rfl)
  exact fun y => (a y).trans (z y)

theorem Track.pull {D : Matrix (Fin n) (Fin n) F}
    (t : Track u k f r) (b : Pulls D (v.basis l) (u.basis k)) :
    Track v l (D *ᵥ f) r := by
  intro z
  rw [← t z,← b z,dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.transpose_transpose]

theorem carry_bound {D : Matrix (Fin n) (Fin n) F} {p q : Fin n → ℤ}
    (e : Carries p q D) (z : ∀ i, f i ≠ 0 → c ≤ p i) :
    ∀ i, (D *ᵥ f) i ≠ 0 → c ≤ q i := by
  intro i t
  change ∑ j, D i j * f j ≠ 0 at t
  obtain ⟨j,_,m⟩ := exists_ne_zero_of_sum_ne_zero t
  exact (z _ (right_ne_zero_of_mul m)).trans (e i j (left_ne_zero_of_mul m))

theorem screen_bound {l₀ : ℤ} {p : Fin n → ℤ}
    (e : ∀ i ∈ L, u.price k i + crown u m i k ≤ p i + l₀)
    (z : Guard u m k f c) :
    ∀ i, screen L f i ≠ 0 → c - l₀ ≤ p i := by
  intro i t
  have d : i ∈ L := by_contra fun b => t (ite_eq_right b)
  rw [screen_self d] at t
  have := e _ d
  have := z _ t
  omega

end NR15.Vote
