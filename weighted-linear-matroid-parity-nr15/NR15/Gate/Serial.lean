import NR15.Gate.Stream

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

variable {f₀ : Mem ℕ} {v₀ : Mem (Msg F)}

theorem stream_past (h : 2*n ≤ i) :
    stream u d b t v f₀ n i = quit F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stream,write,store_other _ _ (by omega),store_other _ _ (by omega)]
    exact ih (by omega)

theorem stream_at (h : i < n) :
    stream u d b t v f₀ n (2*i) = beginRoot F (f₀ i+1) ∧
    stream u d b t v f₀ n (2*i+1) = query u d b t v (f₀ i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff.mp h |>.eq_or_lt with rfl|y
    · rw [stream,write,store_other _ _ (by omega),store_same,store_same]
      exact ⟨rfl,rfl⟩
    rw [stream,write,store_other _ _ (by omega),store_other _ _ (by omega),
      store_other _ _ (by omega),store_other _ _ (by omega)]
    exact ih y

def sendPair {M : Model R V A} (D₀ : Level M) (v : Mem (Vector F)) (m : Test) :=
  probe (entry D₀ v m.2.1,entry D₀ v m.2.2)

theorem shown {M : Model R V A} {D₀ : Level M}
    (z : v₀ (2*l.length) = quit F)
    (h : ∀ i (x : i < l.length), v₀ (2*i) = beginRoot F (l[i].1+1) ∧
      v₀ (2*i+1) = sendPair D₀ v l[i]) :
    Run.Flow.Shows v₀ (Wire.tests D₀ v l) := by
  induction l generalizing v₀ with
  | nil =>
    intro i e
    simp [Wire.tests] at e
    subst i
    exact z
  | cons m l ih =>
    have y := h 0 (List.length_pos_of_mem (List.mem_cons_self ..))
    have v₁ := ih (v₀:=fun i => v₀ (i+2)) (by simpa [Nat.mul_add] using z)
      (fun i a => by
        have t := h (i+1) (by simpa using a)
        rw [Nat.mul_add,Nat.mul_one,show 2*i+2+1 = 2*i+1+2 by omega] at t
        exact t)
    rintro (_|_|i) e
    · exact y.1
    · exact y.2
    exact v₁ i (by simpa [Wire.tests] using e)

theorem Design.letter_eq (p : Design u b D t d a) (g : i < size t) (v : Mem (Vector F)) :
    letter u d b t v i = entry (p.level d.1) v (slot b i) := by
  simp only [entry,Level.token,letter,p.termInk g];rfl

theorem Design.message (p : Design u b D t d a) (h : i < tests t) (v : Mem (Vector F)) :
    query u d b t v i = sendPair (p.level d.1) v (attempt b t i) := by
  obtain ⟨x,y⟩ := p.okay.small _ h
  rw [query,p.letter_eq x,p.letter_eq y];rfl

theorem Design.send (p : Design u b D t d a) (v : Mem (Vector F)) :
    Run.Flow.Shows (serial u d b t v) (Wire.tests (p.level d.1) v (order b t (pick b t v))) := by
  apply shown
  · rw [order_length]
    exact stream_past le_rfl
  intro i h
  have e := h
  rw [order_length] at e
  have y := stream_at (u:=u) (f₀:=(pick b t v).2) (d:=d) (b:=b) (t:=t) (v:=v) e
  rw [order_at h]
  exact ⟨y.1,y.2.trans (p.message (want.mp ((picked ..).atIndex e)).1 _)⟩


end NR15.Gate
