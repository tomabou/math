import NR15.Reed.Dormant
import NR15.Cone.Maps
import NR53.TieLabBlockExtend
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


variable [NeZero m] {e : Fin m ↪ Fin n} {φ : Fin m → Prop}

theorem chosen (h : Cone.Maps e f g) (d : k < f.1) :
    Old.pin n f k = e (Old.pin m g k) := by
  obtain ⟨i,p,t⟩ := h.valid.named k d
  obtain ⟨j,rfl⟩ := h.full _ d p
  have b : (g.2.1.2 k).1 = j.val := h.slots.pin _ d j t
  simp [Old.pin,t,b,(e j).isLt,j.isLt]

theorem matches_step (h : Cone.Maps e f g) (d : k < f.1) :
    (Reel.step n f k).submatrix e e = Reel.step m g k := by
  ext i j
  have v : (orderTag n f).col k (e i) = (orderTag m g).col k i := (h.slots.row k d i).symm
  simp only [Reel.step,submatrix_apply,changeAt,Matrix.add_apply,Matrix.one_apply,
    vecMulVec_apply,Old.delta,Wedge.offset,chosen h d,v,Skew.axis,Pi.single_apply,e.injective.eq_iff]

theorem corresponding (h : Cone.Maps e f g) (d : k < f.1)
    (y : ∀ i, μ (e i) ↔ φ i) :
    Reel.flagged f μ k ↔ Reel.flagged g φ k := by
  constructor
  · rintro ⟨i,w,z⟩
    obtain ⟨j,rfl⟩ := h.full _ d w
    exact ⟨j,(h.slots.zone k d _).mpr w,(y j).mp z⟩
  rintro ⟨i,w,z⟩
  exact ⟨e i,(h.slots.zone k d _).mp w,(y i).mpr z⟩

theorem fixed (a : Reel.Orderly n f)
    (w : ∀ k < f.1, ¬Reel.flagged f μ k → Old.area n f k ⊆ Z)
    (u : k ≤ f.1) : Forest.Block Z (Reel.uncharged f μ k) := by
  induction k with
  | zero =>
    intro i j p
    change ((1 : Matrix (Fin n) (Fin n) F) - 1) i j ≠ 0 at p
    exact (p (by simp)).elim
  | succ k ih =>
    have d : k < f.1 := u
    have g := ih d.le
    unfold Reel.uncharged at *
    by_cases p : Reel.flagged f μ k
    · rw [Filtered.skipped (not_not.mpr p)]
      exact g
    rw [Filtered.taken p]
    refine g.same ?_
    intro i j c
    have z := a.localAt k d i j c
    exact ⟨w k d p z.1,w k d p z.2⟩

theorem cut (h : Cone.Maps e f g) (a : Reel.Orderly n f)
    (y : ∀ i, μ (e i) ↔ φ i) (u : k ≤ f.1) :
    (Reel.uncharged f μ k).submatrix e e = Reel.uncharged g φ k := by
  induction k with
  | zero => exact slice_id _
  | succ k ih =>
    have d : k < f.1 := u
    have t := ih d.le
    have b := fixed (μ:=μ) a (fun k d _ => h.full k d) d.le
    unfold Reel.uncharged at *
    rw [Filtered.chain,Filtered.chain,corresponding h d y]
    split
    · rw [b.slice,t,matches_step h d]
    simpa only [Matrix.mul_one] using t


end NR15.Reed
