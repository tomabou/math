import NR15.Gather.Terms

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool} {z : ℕ × Mem ℕ}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {α₀ : Type} {kr : Batch.Kernel F α₀} {dr : Batch.Driver α₀}
    {J : ListId} {sl : Span} {W₀ : ℝ}
namespace Gather

def wantedAt (b : Board) (t : Tape) (i : ℕ) :=
  decide (extent b ≤ i) && decide (i < extent b + size t)
def request (u : Spec) (b : Board) (t : Tape) : Request :=
  (tall u,tab false (tall u) (wantedAt b t),colorAt u b t)

def term (F : Type) [Field F] [DecidableEq F] : Batch.Kernel F (Link F × Tape) where
  lhs := fun x => left x.1.1.2 (outgoing x.1.1.1 x.2.1) x.2.2
  rhs := fun x => right x.1.1.2 x.2.1 (target x.1.2 (x.2.2 - extent x.1.1.1)).1.1
  after := fun x =>
    let b := x.1.1.1
    let i := x.2.1
    let j := x.2.2.1
    let w := target x.1.2 (j-extent b)
    if existsAt b i w.2 then Root.Port.base x.1.1.2 (outgoing b i) w.1.1 - x.2.2.2 else 0
  pa := by circuit
  pb := by circuit
  pc := by circuit

def terms (u : Spec) (b : Board) (D : Factors F) (t : Tape) : Layout (Link F × Tape) :=
  (((dims u D,(b,D),t),sheet (tall u) (short u) b),request u b t)

theorem raw (u : Spec) (b : Board) (D : Factors F) (t : Tape) (i j : ℕ) :
    (term F).raw (terms u b D t).1.1 j i = probes b t D j i := by
  simp only [term,Batch.Kernel.raw,terms,dims,Batch.inner,probes,endpoint,access,NR53.dot];rfl

def vectors (u : Spec) (b : Board) (D : Factors F) (t : Tape) :=
  readout (term F) (terms u b D t)

theorem wantedAt_iff : wantedAt b t i = true ↔ i ∈ ticketSet b t := by
  simp only [wantedAt,Bool.and_eq_true,decide_eq_true_eq,ticket,slot]
  exact ⟨fun h => ⟨i-extent b,by omega,by omega⟩,by rintro ⟨j,w,h⟩;omega⟩

theorem atTerm (w : i < size t) (p : Design u b D t d a) :
    vectors u b D t (slot b i) =
      (term F).run (terms u b D t).1.1
        (side (sheet (tall u) (short u) b) (color t i)) (slot b i) := by
  have e := p.bounded (in_slot b w)
  change tab (empty F) (tall u) (fun j => if tab false (tall u) (wantedAt b t) j then
    (term F).run (terms u b D t).1.1 (side (terms u b D t).1.2 (p.model.ink j)) j
    else empty F) (slot b i) = _
  rw [tab_in _ _ e.2,tab_in _ _ e.2,ite_eq_left (wantedAt_iff.mpr (in_slot b w)),p.termInk w]
  rfl

theorem table (p : Design u b D t d a) :
    VectorTable b D t (vectors u b D t) := by
  intro i hi
  rw [atTerm hi p]
  have w : Only (rows b) (hue b) (endpoint b D t i) (color t i) :=
    ⟨fun _ h => term_mem h,p.okay.pure _ hi⟩
  apply WP.fill (w.lists p.shape.cover)
  intro j _
  rw [raw,at_slot]

abbrev Plan (F : Type) := (Spec × Board) × Factors F × Tape

theorem quick_terms :
    Quick F (fun a : Plan F => extent a.1.2 + tall a.1.1)
      (fun a => terms a.1.1 a.1.2 a.2.1 a.2.2) := by
  have h := Quick.fixed (F:=F) (fun a : Plan F => extent a.1.2 + tall a.1.1) Fixed.var
  have r := tab_quick (F:=F) (n:=fun a : Plan F => tall a.1.1) (z:=fun _ => false)
    (f:=fun x => wantedAt x.1.1.2 x.1.2.2 x.2) (by circuit) (by circuit) (by circuit)
  have c := (h.thenFixed (g:=fun a => (a.1.1,a.1.2,a.2.2)) (by circuit)).after quick_inks
    fun _ => Nat.le_add_left _ _
  have d₀ := h.thenFixed (g:=fun a => (dims a.1.1 a.2.1,(a.1.2,a.2.1),a.2.2)) (by circuit)
  exact (d₀.pair (h.first.after quick_sheet fun _ => Nat.le_add_right _ _)).pair
    ((h.first.first.thenFixed (g:=tall) (by circuit)).pair
      ((r.enlarge fun _ => Nat.le_add_left _ _).pair c))

end Gather
end NR15.Gate
