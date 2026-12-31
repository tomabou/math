import NR53.WideLabSurveyVisible
import NR53.LeadProject
import NR53.LeadMarked
import NR53.WideLabSurveyTable

/-! The physical predecessor relation gives a directed edge in the pre-crop session. -/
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
open Refill.TraceRun
variable {V : Form F (Fin n → F)}

structure Projected (σ : Session F (Fin n)) (s : Fin n → ℤ) (Z : List (Fin n))
    (x : Refill.File F) (e : Fin m ↪ Fin n) (L : Set (Fin n)) : Prop where
  room : L ⊆ Set.range e
  count : x.count = σ.arg.1.1
  paint : ∀ i, e i ∈ L → tones m x.rows i = sideAt Z s (e i)
  step : ∀ o < σ.arg.1.1, ∃ a, Pass x σ e L o a
  current : (Refill.tag x m).Span 0 x.count Set.univ
  link : ∀ o < x.count, LinkAt x m o

theorem Projected.edge (t : Projected σ s Z x e L) (w : o+1 < σ.arg.1.1)
    (v : Replace.Adaptive.many σ.arg.1.2.1 (σ.arg.1.2.2.1 o) = true)
    (sub : ∀ i, σ.group o i → σ.group (o+1) i)
    (r : ∀ i, σ.group (o+1) i → sideAt Z s i = 1 → σ.group o i)
    (a : σ.address o = (σ.axes i).val)
    (b : σ.address (o+1) = (σ.axes j).val) : Directed (sideAt Z s) i j := by
  obtain ⟨k,f⟩ := t.step o (by omega)
  obtain ⟨l,g⟩ := t.step (o+1) w
  have p := σ.axes.injective (Fin.ext (a.symm.trans f.old))
  have q := σ.axes.injective (Fin.ext (b.symm.trans g.old))
  subst i j
  have d₀ : o+1 < x.count := w.trans_eq t.count.symm
  have c := t.link _ d₀ o rfl (TraceRun.layer x m (o+1)) k l
    ⟨d₀,t.current,fun _ => Iff.rfl,f.pin,f.held,(f.count t.room).mp v,
      fun i y => (g.area _).mpr (sub _ ((f.area i).mp y)),fun i y b =>
      (f.area i).mpr (r _ ((g.area _).mp y) (by
        rw [← t.paint _ (g.inner _ ((g.area _).mp y)),tones,signs,ite_eq_left b]))⟩ g.pin
  rcases c with d|⟨d,z⟩
  · exact .inl (congrArg e d)
  right
  rw [← t.paint _ (f.inner _ ((f.area _).mp f.held)),
    ← t.paint _ (g.inner _ ((g.area _).mp g.held))]
  simp [tones,signs,d,z]

/-! Every logical chain in a marked interval retains a single new pivot. -/
section

theorem MarkedRuns.visible (c : MarkedRuns (D.archive g) s Y.count cut len)
    (d : Postorder.Survey D g s π V Z)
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

namespace Projected
variable (t : Projected (D.session g) s Z x e L)
  (d : Postorder.Survey D g s π V Z)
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
      exact y.survey_increasing d w v
    · rw [Nat.add_assoc]
      exact c.row k w o v

theorem reuses : Postorder.Reuses D g s Z Y.count cut len := by
  intro k w o h i j r l e
  rcases t.direction d y c w h r l with u|⟨a,b⟩
  · exact u
  change sideAt Z s i = sideAt Z s j at e
  omega

end Projected

end

end NR53.Branched.Restitch
