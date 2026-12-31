import NR53.WideLabSupply
import NR53.WhinchatNotice
import NR53.GannetPanel
import NR53.KestrelFlightProgram

/-! Account separately for the width-linear record and the numerical board cost. The only logarithm here is that of the ambient width. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Wide
open Finset Front Front.Archive
open Front.Archive.Wide
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
variable {J : Issuer F} {a : Track F} {z : I → X} {d : Seed F}
  {A : Mem (Event F)} {info : Mem (ℕ × ℕ)}
variable {S : I → Track F} {D : I → Seed F} {R : I → RunData F}
  {L : I → ℕ} {δ : ℝ}
open Cruise.Streaming (Ready)
variable {U : ℕ} {B : I → ℕ} {time : ℕ → ℕ → ℝ} {delay : ℕ → ℕ}
variable {m e C : ℕ}

def openingCount (a : Track F) (U : ℕ) :=
  a.high*U*a.window*(logFactor U)^5*logFactor U

theorem Bounded.panel_eq (h : Bounded a J d U) :
    openingCount a U = panelCount 6 a.high U := by
  unfold openingCount panelCount
  rw [h.count]
  ring

theorem Bounded.core_price (h : Bounded a J d U) (p : 0 < δ) :
    a.coreCost δ a.depthLimit ≤ 2772 * price δ 6 a.high U := by
  have y := h.selected.toSound
  have c := core_storage y p.le
  have r := rate_root y h.count p.le 0
  rw [Nat.cast_zero,zero_mul,add_zero] at r
  have f := full_rate a h.cols h.mass y δ 0
  linarith only [c,r,f,base_price (by decide : 1 ≤ 6) δ a.high U]

theorem Bounded.paid_time {u : ℕ} (h : Bounded a J d U) (p : 0 < δ)
    (w : (u:ℝ) ≤ C*(a.coreCost δ a.depthLimit + openingCount a U)) :
    (u:ℝ) ≤ (↑(C*2773):ℝ)*price δ 6 a.high U := by
  rw [h.panel_eq] at w
  have t := add_le_add (h.core_price p) (panel_price 6 U h.positive p.le)
  refine w.trans ((mul_le_mul_of_nonneg_left t (Nat.cast_nonneg C)).trans_eq ?_)
  push_cast
  ring

/-! Build the service from the measured implementation. Only the output projection of that program is used to supply the record. -/
abbrev Delivered (F : Type) := (Payload F × Front.Packet F) × ℕ × RunData F

abbrev Producer (F : Type) [Field F] [DecidableEq F] :=
  Code F (Launch F × Seed F) (Delivered F)

def Produces (J : Issuer F) (δ : ℝ) (q : Producer F) (C : ℕ) :=
  ∀ i : Instance J,
    let a := i.val.1
    let t := q.run (entry i)
    ∃ r, t.1 = signal a r ∧ checked a r ∧
      recordCost r.1 a.stops ≤ C*openingCount a i.val.2.2 ∧
      (t.2:ℝ) ≤ C*(a.coreCost δ a.depthLimit + openingCount a i.val.2.2)

def delivered (q : Producer F) (i : Instance J) : RunData F := (q.run (entry i)).1.2.2

def from_program (p : 0 < δ) {q : Producer F} (v : Produces J δ q C) :
    Service J δ (price δ 6) logFactor := by
  have t (i : Instance J) :
      let a := i.val.1
      let r := delivered q i
      (q.run (entry i)).1 = signal a r ∧ checked a r ∧
      recordCost r.1 a.stops ≤ C*panelCount 6 a.high i.val.2.2 ∧
      ((q.run (entry i)).2:ℝ) ≤ (↑(C*2773):ℝ)*price δ 6 a.high i.val.2.2 := by
    obtain ⟨r,e,h,u,b⟩ := v i
    have f : delivered q i = r := by unfold delivered; rw [e]; rfl
    dsimp only
    rw [f,← i.property.panel_eq]
    exact ⟨e,h,u,i.property.paid_time p b⟩
  exact supply p (by decide : 1 ≤ 6) (delivered q) (fun i => (t i).2.1)
    ⟨q,C*2773,fun i => ⟨(t i).1,(t i).2.2.2⟩⟩ (C:=C) (fun i => (t i).2.2.1)

/-! Instantiate the grid reader with a delayed scalar price and a boundary matrix. The price identity is needed only at endpoints inside the valid range. -/
section
open Front.Look Front.Look.ScanEnv Incremental

def render (x : LampIn F) : Scope.Plate F :=
  pricedFrame x.1.1 x.1.2 x.2.1 x.2.2.1.1 x.2.2.1.2 x.2.2.2

def projector (F : Type) [Field F] [DecidableEq F] : Projector F where
  make := render
  fixed := by
    have a := Fixed.var (F:=F) (X:=LampIn F)
    exact fixed_pricedFrame a.fst.fst a.fst.snd a.snd.fst
      a.snd.snd.fst.fst a.snd.snd.fst.snd a.snd.snd.snd
  project := by
    intro n J m U H _ D R P x w base ρ S v r h u g
    exact (g.project (u.trans_eq w.state.root.data.length.symm) h.valid_price).symm

end

/-! An unconditional width-linear implementation of the numerical experiment, with exponent six on the logarithm. The same implementation supplies its final sparse transcript. -/
theorem numerical (J : Issuer F) (p : 0 < δ) :
    Nonempty (Service J δ (price δ 6) logFactor) := by
  obtain ⟨q,C,k⟩ := Incremental.executable J p (projector F)
  have h : Produces J δ q C := by
    intro i
    have v := i.property
    exact k v.selected v.sparse v.cols v.mass v.init v.fits
  exact ⟨from_program p h⟩

end NR53.Phys.Uncut.Timeline.Track.Wide
