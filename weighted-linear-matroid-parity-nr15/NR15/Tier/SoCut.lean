import NR15.Tier.SnSupply

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r h n m l o j d W : ℕ}
  {T : Selection r}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


variable {K' : Matrix (Fin n) (Fin n) F}

variable {b' : ℕ} {book : Layout b' T n} {τ : Account n}

variable {w : Review.Data F}

variable {ν : Fin n → Prop} {V₁ V₂ : Matrix (Fin n) (Fin n) F}


theorem Supply.colors (t : Supply w book α K P A)
    (p : BasisMove book G) : Transmit.Block w.file.rows G := by
  have h := t.ready.twin
  apply Transmit.separated
  intro i j b
  rcases p.group i j b with rfl|⟨k,g,f,rfl,rfl⟩
  · rfl
  have v : Branched.signs (rowBits n w.file.rows) (book.leg (k,g)) =
      Branched.signs (rowBits n w.file.rows) (book.leg (k,f)) := by
    cases g <;> cases f
    · rfl
    · exact h k
    · exact (h k).symm
    rfl
  simp only [Branched.signs,Branched.rowBits,decide_eq_true_eq] at v
  split_ifs at v <;> tauto

theorem transform (p : Alike κ κ' ν)
    (u : Orderly n κ) (t : Orderly n κ')
    (q : IsUnit (Reel.full n κ 0 κ.1))
    (x : Pulls D₀ (Old.basis n κ' κ'.1) (Old.basis n κ κ.1)) :
    D₀ = (Shoal.charged κ' ν)⁻¹ * Shoal.charged κ ν := by
  have y : Pulls D₀ (Old.basis n κ' κ'.1)
      (Gauge.relabel (Old.basis n κ κ.1) (1 : Matrix (Fin n) (Fin n) F)) := by
    intro i
    rw [x]
    simp [Gauge.relabel]
  have e := pulls_full y
  have f : IsUnit (uncharged κ ν κ.1) := by
    rw [u.factor ν] at q
    rw [Matrix.isUnit_iff_isUnit_det,det_mul] at q
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul q.ne_zero))
  have s := p.untouched (k:=κ.1) le_rfl
  rw [one_mul,t.factor ν,u.factor ν,← p.size,← s,Matrix.mul_assoc] at e
  have j := f.mul_left_cancel e
  have l := t.markedUnit ν
  rw [← p.size] at l
  rw [Shoal.charged,Shoal.charged,← p.size,← j,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp l),one_mul]

theorem retied_action (e : Extracted z μ X root J M α Y A)
    (s : Intro w book α z C P A A₀ D₀)
    (p : Alike (bundle z μ) w.file.tape ν) :
    D₀ = (Shoal.charged w.file.tape ν)⁻¹ * Shoal.charged (bundle z μ) ν := by
  obtain ⟨_,l⟩ := s.supply.kept
  have q := s.supply.ready.size
  have h : IsUnit (Reel.full n (bundle z μ) 0 (bundle z μ).1) := by
    rw [e.count];exact full_unit e.kept
  refine transform p (orderly e.kept.taped e.count) (orderly l.taped q) h ?_
  rw [Old.final_basis e.kept.taped e.count,Old.final_basis l.taped q]
  exact s.stage.pull

theorem Breakdown.live (b : Breakdown solver w W G D V₁ V₂)
    (s : Supply w book α C P A) (t : Service solver w book α β P Q A B G D O) :
    Transmit.Middle w.file.rows (Review.hot_output solver w).2.2
      (Review.archiveAll solver w) V₁ V₂ G :=
  ⟨b.before,b.after,b.oldV,b.newV,t.joined.rows,s.colors t.joined.motion.gauge⟩

theorem Breakdown.act (b : Breakdown solver w W G D V₁ V₂) :
    D = (Shoal.charged (Review.hot_output solver w).1.1 (revised w n))⁻¹ *
      Transmit.center V₁ V₂ G * Shoal.charged w.file.tape (revised w n) := by
  rw [b.action,Matrix.mul_inv_rev,Transmit.center]
  simp only [Matrix.mul_assoc]

end NR53.Repair.Actual.Middle.Veil
