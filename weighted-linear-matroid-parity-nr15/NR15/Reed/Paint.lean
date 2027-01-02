import NR15.Pine.Equal
import NR15.Reed.Slot
import NR15.Tier.RaEngine
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reed


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}
open NR53.Repair NR53.Repair.Actual.Forest Matrix NR15.Pine
variable {i₀ : Fin n}


variable {y' : Tableau F} {s₀ : Fin n → Bool}

theorem same (h : Laurel.Preserved n (proxy x f) (proxy y' g) (Pine.plain n f μ)) :
    Reel.Alike f g μ := by
  refine ⟨h.count,?_,?_⟩
  · intro k d i
    have t := Set.ext_iff.mp (h.group k d) i
    exact Bool.eq_iff_iff.mpr t.symm
  intro k d l
  have z : f.1 = g.1 := h.count
  exact Pine.equal d (d.trans_eq z) (h.same k ⟨d,fun ⟨i,g,y⟩ => l ⟨i,y,g⟩⟩)

theorem unit (a : Reel.Orderly n f) (b : k ≤ f.1) :
    IsUnit (Reel.uncharged f μ k) :=
  Filtered.unit fun o d _ => a.unit o (d.trans_le b)

theorem step_grade (q : Spur.Proper n d f k) (w : ∀ i : Fin n, s₀ i = true ↔ i.val < d) :
    Skew.Graded (Reel.step n f k) s₀ id := by
  intro i j h
  by_cases t : i = j
  · subst j; rfl
  by_cases u : j = Old.pin n f k
  · subst j
    have b : Old.delta n f k i ≠ 0 := by
      intro b
      simp [Reel.step,changeAt,Matrix.vecMulVec_apply,b,t] at h
    exact Bool.eq_iff_iff.mpr (((w i).trans ((q.color i b).trans (w _).symm)).symm)
  exact (h (by simp [Reel.step,changeAt,Matrix.vecMulVec_apply,Pi.single_apply,t,u])).elim

theorem paint (p : ∀ {k}, k < f.1 → Spur.Proper n d f k)
    (w : ∀ i : Fin n, s₀ i = true ↔ i.val < d) (e : k ≤ f.1) :
    Skew.Graded (Reel.uncharged f μ k) s₀ id := by
  induction k with
  | zero =>
    intro i j h
    by_cases b : i = j
    · subst j;rfl
    exact (h (Matrix.one_apply_ne b)).elim
  | succ k ih =>
    have a : k < f.1 := e
    have y := ih a.le
    unfold Reel.uncharged
    by_cases m : Reel.flagged f μ k
    · rw [Filtered.skipped (not_not.mpr m)]
      exact y
    rw [Filtered.taken m]
    intro i j h
    obtain ⟨r,u,z⟩ := Repair.mul_trace h
    exact (step_grade (p a) w r j z).trans (y i r u)


end NR15.Reed
