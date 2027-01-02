import NR15.Port.Survey

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Postorder NR53.Branched.Reduce.Peel
variable {S : Selection m} {J : Selection p} {w : Fin p → ℤ} {L : Prices m h}
  {e : Reprice.Task (Ordinary.Name p S) n} {i : Fin n} {z : Depot F}
  {y : Tableau F} {v : Addr} {l : Ordinary.Answer} {M : Mat F m p}
  {α β : Spin.Structure (Fin n)} {c : Upper (Fin n)}
  {A B : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ μ : Replace.Packet F}
  {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C : Matrix (Fin n) (Fin n) F}
  {Y : Restart.Labels} {bits : Mem Bool}
open NR15.Root.Weave NR53.Repair.Actual.Middle.Veil.Release
open NR53.Branched.Restitch NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed

/-- Remove isolated partners on the rectangular tableau, keeping every
active singleton. No dummy column is used as a pivot. -/
def color (e : Reprice.Task (Ordinary.Name p S) n) (s : Fin n → Bool) (i : Fin n) :=
  if dummyRow e i then false else s i

def cleanBits (n : ℕ) (off bits : Mem Bool) :=
  tab false n fun i => if off i then false else bits i

def quiet (n d : ℕ) (off : Mem Bool) (y : Tableau F) : Tableau F :=
  ((n,cleanBits n off y.1.2.1,rectangle d n fun i j =>
    if off j then 0 else y.1.2.2 i j),tab 0 n fun i => if off i then 0 else y.2 i)

theorem Identified.paint (g : Identified Y e) (i : Fin n) :
    cleanBits n Y.tags.2.2.2 bits i.val = color e (Bands.colors n bits) i := by
  simp only [cleanBits,tab_in _ _ i.isLt,g.dummy,color]
  rfl

theorem Identified.fees (g : Identified Y e) (d : ℕ) (y : Tableau F) (i : Fin n) :
    (quiet n d Y.tags.2.2.2 y).2 i.val = maskFee e (leafFees n y) i := by
  simp only [quiet,tab_in _ _ i.isLt,g.dummy,maskFee]
  rfl

theorem color_eq (h : i ∈ active e) : color e s i = s i := ite_eq_right h

theorem sign_eq (h : i ∈ active e) : signs (color e s) i = signs s i := by
  simp [signs,color_eq h]

theorem color_on (e : Reprice.Task (Ordinary.Name p S) n) (s : Fin n → Bool) (i : Fin n)
    (h : color e s i = true) : i ∈ active e ∧ s i = true := by
  unfold color at h
  split at h
  · contradiction
  next a => exact ⟨a,h⟩

theorem silent_legal (u : Legal τ (signs s) A) :
    Legal (maskFee e τ) (signs (color e s)) (mute e A) := by
  intro i j h
  have g := mute_legal e u i j h
  rw [mute_at] at h
  split at h
  · contradiction
  next a =>
    rw [sign_eq (e:=e) (i:=i) (not_or.mp a).1,sign_eq (e:=e) (i:=j) (not_or.mp a).2]
    exact g

theorem silent_blank (u : Blank α A) : Blank α (mute e A) := by
  intro i j a
  simp [mute_at,u i j a]

open NR53.Skew
theorem silent_read (g : Identified Y e) (w₁ : ∀ i : Fin n, s i = true → i.val < d)
    (a : Flip.Encodes y.1 (Spin.physical A) s) :
    Flip.Encodes (quiet n d Y.tags.2.2.2 y).1 (Spin.physical (mute e A)) (color e s) := by
  have u : Bands.colors n y.1.2.1 = s := funext a.color
  refine ⟨rfl,fun i => (g.paint i).trans (by rw [u]),?_,(mute e A).table_alt _,?_⟩
  · intro i j h
    obtain ⟨f,b⟩ := color_on e s i h
    change rectangle d n (fun r c => if Y.tags.2.2.2 c then 0 else y.1.2.2 r c) i.val j.val = (mute e A).val (axis F i) (axis F j)
    rw [rectangle_in _ (w₁ i b) j.isLt,a.row i j b,mute_at]
    simp only [g.dummy,show ¬dummyRow e i from f,false_or]
    rfl
  intro i j h
  change (mute e A).val (axis F i) (axis F j) ≠ 0 at h
  rw [mute_at] at h
  split at h
  · contradiction
  next f =>
    rw [color_eq (e:=e) (i:=i) (not_or.mp f).1,color_eq (e:=e) (i:=j) (not_or.mp f).2]
    exact a.graded _ _ h


end NR15.Port
