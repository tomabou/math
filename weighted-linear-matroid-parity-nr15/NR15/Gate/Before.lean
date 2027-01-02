import NR15.Gate.Admit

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

theorem Entries.earlier (h : Entries P z)
    (_m : i < z.1) (j₀ : k ∈ P) (l : k < z.2 i) : ∃ j < i, z.2 j = k := by
  obtain ⟨j,a,rfl⟩ := (h.mem _).mp j₀
  refine ⟨j,lt_of_not_ge fun g => ?_,rfl⟩
  rcases g.eq_or_lt with r|r
  · exact l.ne (congrArg _ r.symm)
  exact l.not_ge (h.order _ _ r a).le

theorem before {m : Test} {l' : Schedule} (h : order b t z = l ++ m :: l') :
    l.length < z.1 ∧ m = attempt b t (z.2 l.length) ∧
      ∀ j < l.length, attempt b t (z.2 j) ∈ l := by
  have v : l.length < (order b t z).length := by rw [h];simp
  have v₀ := v
  rw [order_length] at v₀
  refine ⟨v₀,?_,?_⟩
  · have k := order_at v
    simp only [h] at k
    simpa using k
  intro j w
  have k := order_at (w.trans v)
  simp only [h,List.getElem_append_left w] at k
  rw [← k]
  exact List.getElem_mem _

def Done (p : Design u b D t d a) (v : Mem (Vector F))
    (o : Atlas (rows b) (cols b) (axis b D)) (r : Reply F)
    (H : Finset ℕ) (T : Caps) (opt : Option Test) :=
  Solved p.model (ticketSet b t) (probes b t D) (order b t (pick b t v)) o r H T opt

theorem Done.none (c : Done p v o rt H₀ T none) (g : VectorTable b D t v) :
    First b D t ∅ 0 := by
  refine Or.inl ⟨rfl,rfl,?_⟩
  intro i h P s e
  have z := g.invite p.okay h s e
  obtain ⟨j,y,u⟩ := ((picked ..).mem _).mp z
  exact missed (c.outcome.failed _ (in_order.mpr ⟨j,y,congrArg _ u⟩)) _ s e

theorem Done.some {m : Test} (c : Done p v o rt H₀ T (some m)) (g : VectorTable b D t v) :
    ∃ i < tests t, m = attempt b t i ∧ (∀ j < i, denied b D t j) ∧
    ∃ P, Best (rows b) (task b D t i) P ∧
      Mask P (selected p.model (full F) (transit b) (b,D) rt) := by
  obtain ⟨_,l,r,h₁,h₂⟩ := c.outcome.winning
  obtain ⟨x,rfl,k⟩ := before h₁
  have w := picked b t v
  have h := want.mp (w.atIndex x)
  refine ⟨_,h.1,rfl,?_,?_⟩
  · intro j y Q s e
    have z := g.invite p.okay (y.trans h.1) s e
    obtain ⟨j',y',u⟩ := w.earlier x z y
    exact missed (h₂ _ (by simpa only [u] using k j' y')) _ s e
  obtain ⟨P,v₀,m⟩ := winner (sens:=full F) (x:=(b,D)) c.outcome rfl
    (fun _ => p.low) (mask:=transit b) (fun _ => tr_iff)
  simp only [attempt,at_slot] at v₀
  exact ⟨P,v₀,m⟩


end NR15.Gate
