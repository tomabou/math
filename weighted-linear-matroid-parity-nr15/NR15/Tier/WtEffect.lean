import NR15.Tier.WtTrack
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


theorem rise {t₀ : ℤ} (q : RunsTo u color m) (s : u.basis 0 = LinearMap.id) (d : k < m)
    (a : Track u k f r) (b : Track u m f' r)
    (e : ∀ i, f' i ≠ 0 → c ≤ u.price m i)
    (z : ∀ i ∈ u.zone k, t₀ + crown u m i k ≤ c) :
    Raised u k f (t₀ + (u.dur k:ℤ)) := by
  obtain ⟨x,l,w⟩ := retreat q (show k+1 ≤ m from d) b e
  have h := q _ d
  have y := a.unique s q d.le (l.prev h)
  have p := congrFun y (u.top k)
  rw [change_vector,h.off,zero_mul,add_zero] at p
  intro i m a
  have u₁ := congrFun y i
  rw [u₁,change_vector,p,add_sub_cancel_right] at a
  have t := w _ a
  have b₀ := z _ m
  rw [crown,u.tall_next,ite_eq_left m] at t
  rw [crown] at b₀
  omega

theorem end_track (a : Segment u color k b w) :
    Track u k (Repair.center w (u.columns k b)) (fun z => u.basis (k+b) z w) := by
  intro z
  dsimp only
  rw [a.basis,chainMap,LinearMap.comp_apply,Matrix.toLin'_apply]
  let t := changeAt w (summed (u.columns k b))
  let y := u.basis k z
  have g : t *ᵥ axis F w = Repair.center w (u.columns k b) := by
    ext i
    simp [t,Repair.center,change_vector,axis,Pi.single_apply,eq_comm]
  rw [← g]
  change (t *ᵥ axis F w) ⬝ᵥ y = (tᵀ *ᵥ y) w
  rw [← axis_dot (tᵀ *ᵥ y) w,dotProduct_mulVec,← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

theorem end_cost (a : Segment u color k b w) (g : i ∈ u.zone k) :
    u.price k (u.top k) + crown u (k+b) i k = u.price (k+b) w := by
  have p : u.top k = w := a.same 0 a.positive
  rw [p,a.pivot_cost le_rfl,outerPrices,ite_eq_left rfl,crown]
  have d (r : ℕ) (e : r ≤ b) : u.tall (k+r) i = u.tall k i + u.now k r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.add_succ,u.tall_next,ite_eq_left (a.nested (Nat.zero_le _) e g),
        ih (Nat.le_of_succ_le e),u.now_next,add_assoc]
  rw [d _ le_rfl]
  omega

end NR15.Vote
