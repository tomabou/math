import NR53.InitLabPeriodBoundary
import NR53.TieLabGaugeTrim

/-! The original deterministic choice of axes still gives the identical exterior value after deleting every two-axis slip. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}

theorem Explains.compressed {E₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    (u : Explains w.atom L A₀ A)
    (g : Logbook xs X w.root π p s P A₀)
    (par : Parallel P (Recover.forget A))
    (wide : Spacious X)
    (q : PairProduct (twos xs) E₀) (eq : A₀ = E₀.trans A₁) :
    Explains w.atom L A₁ A := by
  intro J w b x y a
  obtain ⟨h,Z,n,m,c,r⟩ := u a
  have raw : Wedge.Raw P w x := (par _ _).mpr ⟨b,y,J,a⟩
  have z := g.whole wide raw n r
  refine ⟨h,Z,n,m,c,?_⟩
  exact r.trans (by rw [eq,LinearEquiv.trans_apply,q.fixed z])

/-! The stripped chart records the exact elementary operations used on the visible axes. -/
section
open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}

def axisChange (μ : Fin n → Fin n) (mp : Mem (ℕ × F × F)) :=
  byPair μ (fun i => (mp i.val).2)

structure Shorn (w : Casting n m) (c : Stock F) (a μ : Fin n → Fin n)
    (π p s : Fin n → ℤ) (L : Set (Fin n)) (A : Tagged F (Fin n) (Fin (m+n)))
    (C D : Matrix (Fin n) (Fin n) F) (z : Layer F) (R : Reduce.Peel.State F)
    (X : Upper (Fin n)) (P : FamilyOut F (Fin n)) (A₀ : Op) : Prop where
  trace : Reduce.Peel.Trace n (extract z) R.1
  tape : Upper.Kept (Branched.orderTag n R.1).Known false 0 X w.root (rawFee n R.2.2) p s P A₀
  length : R.1.1 = X.nodes
  cover : X.zone = L
  lower : Markers w c (rawFee n R.2.2) s X
  direct : ∀ i j, X.full.together i j → a i = a j
  converse : ∀ i ∈ L, ∀ j ∈ L, a i = a j → X.full.together i j
  outside : ∀ i ∉ L, rawFee n R.2.2 i = p i
  silent : ∀ i j, X.full.together i j → D i j = 0
  stored : ∀ v : Alt D, Spin.physical (forestForm (matrixForm v) A₀) =
    Repair.transport (axisChange μ R.2.1) C
  choices : Explains w.atom L A₀ A
  unit : IsUnit (axisChange μ R.2.1)
  valid : ∀ i : Fin n, (R.2.1 i.val).2.2 = 0 ∨ (R.2.1 i.val).1 = (μ i).val
  fixed : ∀ i ∈ X.hidden, (R.2.1 i.val).2 = (1,0) ∧ rawFee n R.2.2 i = π i

theorem Shorn.openAt (e : Shorn w c a μ π p s L A C D z R X P A₀) (v : Alt D) :
    Spin.Blank X.full (matrixForm v) :=
  fun i j t => (matrix_at v i j).trans (e.silent i j t)

/-! One projection preserves the response labels, representation of the alternating form and all virtual leaves. -/
set_option maxHeartbeats 1300000 in
theorem Screen.normalize [NeZero n] (r : Screen w c a π p s L A C D z X P A₀)
    (par : Parallel P (Recover.forget A)) (e : Boundary w c μ L)
    (odd : ∀ i, s i % 2 = 1) (fee : ∀ i, π i = fees i.val) :
    ∃ Y Q A₁, Shorn w c a μ π p s L A C D z (trim n (extract z) fees) Y Q A₁ ∧
      Parallel Q (Recover.forget A) := by
  obtain ⟨xs,k,_,u,Y,Q,v,h,pa⟩ := Mixed.forest r.tape odd
  have left := r.lower.along h
  have cover := h.zone.trans r.cover
  have wide := left.large e
  obtain ⟨Z,B,E,j,g,t₀,b₀⟩ := Mixed.strip v wide odd
  have old := r.length.trans k.symm
  have path := Reduce.stack u old
  have d := v.partners wide (left.swaps e cover v)
  let R := trim n (extract z) fees
  have f : Reduce.Peel.Gathers μ (Fold.fold xs) π R :=
    Reduce.Peel.gather path d (fun i => (fee i).symm)
  have pc : rawFee n R.2.2 = posted (Fold.fold xs) π := funext f.2.2
  have av : axisChange μ R.2.1 = byPair μ (totalMix μ (twos (Fold.fold xs))) :=
    congrArg (byPair μ) (funext fun i => (f.2.1 i).1)
  have both := h.trans j
  have qa : Parallel Q (Recover.forget A) := fun w x => (pa w x).trans (par w x)
  refine ⟨Z,Q,B,?_,qa⟩
  change Shorn _ _ _ _ _ _ _ _ _ _ _ _ R _ _ _
  refine ⟨⟨xs,⟨old,u⟩,f.1⟩,?_,f.1.1.trans g.length,j.zone.trans cover,?_,
    fun i j c => r.direct i j (both.shape.cross c),
    fun i a j b e => both.shape.back (r.converse i a j b e),?_,
    fun i j c => r.silent i j (both.shape.cross c),?_,
    r.choices.compressed v qa wide t₀ b₀,?_,fun i => (f.2.1 i).2,?_⟩
  · rw [pc]
    exact g.kept f.1.2
  · rw [pc]
    exact (left.posted e cover v).along j
  · intro i e
    rw [pc,posted,no_change v.under (by rw [cover];exact e),add_zero,r.outside _ e]
  · intro v
    rw [av,← r.stored v,b₀]
    exact (raw_cut t₀ d (B.trans (pairing (matrixForm v)))).symm
  · rw [av]
    obtain ⟨_,_,b⟩ := Actual.Gauge.inverse t₀ d
    exact ⟨⟨_,_,mul_eq_one_comm.mp b,b⟩,rfl⟩
  intro i u
  rw [j.hidden] at u
  obtain ⟨a,b⟩ := Mixed.untouched (v.external wide) d (i:=i) (fun g => g u)
  rw [(f.2.1 i).1,a,pc,posted,b,add_zero]
  exact ⟨rfl,rfl⟩

end

end NR53.Branched.Rescan.Period
