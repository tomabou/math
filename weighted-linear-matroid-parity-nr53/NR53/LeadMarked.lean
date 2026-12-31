import NR53.LeadProject
import NR53.LeadPass

/-! Along a run of broad children with no newly arriving row, the parent rule is transitive. Equal sides at the two endpoints force equal pin addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
variable {Z W : List (Fin n)} {cut len : ℕ → ℕ} {cnt : ℕ} {b : Bool}
  {A : Form F (Fin n → F)} {Y : Postorder.Job F} {u : Fin n ≃ Fin Y.width}
  {lag : Grid ℤ}

section

structure BroadSteps (σ : Session F (Fin n)) (s : Fin n → ℤ) (Z : List (Fin n))
    (cnt : ℕ) (cut len : ℕ → ℕ) : Prop where
  wide : ∀ k < cnt, ∀ l < len k,
    Replace.Adaptive.many σ.arg.1.2.1 (σ.arg.1.2.2.1 (cut k+l)) = true
  row : ∀ k < cnt, ∀ l < len k, ∀ i,
    σ.group (cut k+(l+1)) i → sideAt Z s i = 1 → σ.group (cut k+l) i

namespace Traced
variable (t : Traced (D.session g) s Z x e L)
  (d : Postorder.Prepared D g b α π q s P₀ B A Z W)
  (y : Postorder.Runs D g Y u cut len lag)
  (c : BroadSteps (D.session g) s Z Y.count cut len)
include t d y c

theorem direction (w : k < Y.count) (v : o ≤ len k)
    (r : (D.session g).address (cut k) = (g i).val)
    (h : (D.session g).address (cut k+o) = (g j).val) :
    Directed (sideAt Z s) i j := by
  induction o generalizing j with
  | zero =>
    rw [Nat.add_zero] at h
    exact .inl (g.injective (Fin.ext (r.symm.trans h)))
  | succ o ih =>
    have z := y.top w
    obtain ⟨_,j',p⟩ := d.point (show cut k+o < D.count by omega)
    have x := ih (j:=j') (by omega) p.selected
    have a : cut k+o+1 < (D.session g).arg.1.1 := show cut k+o+1 < D.count by omega
    rw [← Nat.add_assoc] at h
    refine x.trans (t.edge a (c.wide k w o v) ?_ ?_ p.selected h)
    · rw [Nat.add_assoc]
      exact y.increasing d w v
    · rw [Nat.add_assoc]
      exact c.row k w o v

theorem reuses : Postorder.Reuses D g s Z Y.count cut len := by
  intro k w o h i j r l e
  rcases t.direction d y c w h r l with u|⟨a,b⟩
  · exact u
  change sideAt Z s i = sideAt Z s j at e
  omega

end Traced

end

/-! Broadness and row inclusion need only be checked in the old archive. All flipped coordinates are already marked by the run partition. -/
structure MarkedRuns (κ : Archive F (Fin n)) (s : Fin n → ℤ)
    (cnt : ℕ) (cut len : ℕ → ℕ) : Prop where
  wide : ∀ k < cnt, ∀ l < len k, ∃ j, κ.zone (cut k+l) j ∧
    IndexStack.wide j {i | κ.zone (cut k+l) i}
  row : ∀ k < cnt, ∀ l < len k, ∀ i,
    κ.zone (cut k+(l+1)) i → s i = 1 → κ.zone (cut k+l) i

theorem MarkedRuns.broad (c : MarkedRuns (D.archive g) s Y.count cut len)
    (d : Postorder.Prepared D g b α π q s P₀ B A Z W)
    (y : Postorder.Runs D g Y u cut len lag) :
    BroadSteps (D.session g) s Z Y.count cut len := by
  constructor
  · intro k w l v
    obtain ⟨j,h,p⟩ := c.wide _ w _ v
    have a := y.top w
    obtain ⟨_,_,f⟩ := d.point (show cut k+l < D.count by omega)
    rw [Replace.Adaptive.many,decide_eq_true_eq]
    exact (two_more (f:=g) (enumerate_spec _ _) g.injective
      (fun i => (f.area i).symm) (fun i _ => g.surjective i) h).mpr p
  intro k w l v i t h
  have a := y.top w
  obtain ⟨_,_,f⟩ := d.point (show cut k+l < D.count by omega)
  obtain ⟨_,_,r⟩ := d.point (show cut k+(l+1) < D.count by omega)
  apply (f.area _).mp
  have t' := (r.area i).mpr t
  by_cases b : i ∈ Z
  · have j := y.flips k w i ((d.readable.flip i).mpr b)
    exact (j l v.le).mpr ((j _ v).mp t')
  apply c.row _ w _ v _ t'
  simpa [sideAt,onSide,b] using h

end NR53.Branched.Restitch
