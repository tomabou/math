import NR15.Flag.RTConserve
import NR15.Tier.SwFirst
import NR53.WideLabCircuitSeries

/-! A witness at a slot persists until the next repair checkpoint. Equal
pivots are essential here, but their domains are allowed to grow. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {e f : Ext F (Fin n → F)} {w d₀ : ℤ}
open Wedge.Spin.Deferred.Circuit

theorem enlarged (h : OnAxes L e) (g : L ⊆ Y₀) : OnAxes Y₀ e := by
  induction h with
  | zero => exact .zero
  | unit => exact .unit
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.scale c
  | left m _ a => exact a.left (g m)

theorem step (h : Row u color k)
    (c : Exposure (u.price k) (Branched.signs color) w d₀ (push (u.basis k) e) f)
    (z : focus (u.top k) f = f) (g : OnAxes (u.zone k) (push (u.basis k) e))
    (p : d₀ % 2 = 0) :
    Exposure (u.price (k+1)) (Branched.signs color) w d₀ (push (u.basis (k+1)) e) f ∧
      OnAxes (u.zone k) (push (u.basis (k+1)) e) := by
  let a := u.top k
  let v : Fin n → F := fun i => u.col k i + axis F i a
  have b : v a = 1 := by simp [v,a,axis,h.off]
  have y : offset a v = u.col k := funext fun i => add_sub_cancel_right _ _
  have r : Allowed (u.price k) (Branched.signs color) a v := by
    intro i t
    by_cases r : i = a
    · subst i;exact ⟨le_rfl,rfl⟩
    have l : u.col k i ≠ 0 := by simpa [v,axis,r,Ne.symm r] using t
    obtain ⟨_,m,l⟩ := h.support i l
    exact ⟨l,by simp [Branched.signs,a,m]⟩
  have t : Matrix.toLin' (changeAt (u.top k) (u.col k))ᵀ = rebase a v := by
    rw [← Old.shear_eq,y]
  rw [h.move,t,compose]
  refine conserve c z b (fun i => ?_) p r (show 0 < (u.dur k:ℤ) by exact_mod_cast h.positive) h.held g ?_
  · unfold Branched.signs
    split <;> decide
  intro i j
  rw [h.costs,ite_eq_left j]

theorem conserved (h : Segment u color o b s)
    (c : Exposure (u.price (o+1)) (Branched.signs color) w d₀
      (push (u.basis (o+1)) e) f)
    (z : focus (u.top o) f = f) (g : OnAxes (u.zone o) (push (u.basis (o+1)) e))
    (p : d₀ % 2 = 0) (v : wipe f ≠ 0) :
    Reaches (u.price (o+b)) w (push (u.basis (o+b)) e) := by
  have r : ∀ k < b, Exposure (u.price (o+k+1)) (Branched.signs color) w d₀
      (push (u.basis (o+k+1)) e) f ∧ OnAxes (u.zone (o+k)) (push (u.basis (o+k+1)) e) := by
    intro k a
    induction k with
    | zero => exact ⟨c,g⟩
    | succ k ih =>
      obtain ⟨t,v⟩ := ih (by omega)
      have q₀ := h.same 0 h.positive
      rw [Nat.add_zero] at q₀
      apply step (h.rows _ a) t _ _ p
      · rw [h.same _ a,← q₀];exact z
      exact enlarged v (h.nested (Nat.le_succ _) a)
  have a := h.positive
  have t := (r (b-1) (by omega)).1
  rw [show o+(b-1)+1 = o+b by omega] at t
  exact exposed t v


end NR15.Flag.RT
