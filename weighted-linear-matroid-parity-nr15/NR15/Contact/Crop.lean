import NR15.Contact.MovePay
import NR15.Chart.Resume
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}

theorem muted {f : Refill.File F} {D : Matrix (Fin m) (Fin m) F}
    (mk : Restart.Marks τ c) (b : Flip.Encodes f.table.1 D (rowBits m f.rows))
    (i j : Fin m) :
    readable m (cleanFile f c).table i j =
    if c i.val = 0 then if c j.val = 0 then D i j else 0 else 0 := by
  have t : Spin.physical (matrixForm b.alt) = D := by ext i j;exact matrix_at b.alt i j
  have g := table_read (x:=f) (H:=matrixForm b.alt) mk (by rw [t];exact b)
  rw [same_board g]
  change (mute τ (matrixForm b.alt)).val _ _ = _
  rw [mute_at,mk i,mk j]
  by_cases a : dummyRow τ i <;> by_cases q : dummyRow τ j <;> simp [a,q]
  exact matrix_at b.alt i j

theorem copied {f : Branched.Shrink F} (b : Flip.Encodes f.2.1.1 C s) (g : Assign f.1 e s)
    (mk : Restart.Marks τ c) :
    Copy C (readable m (convert (Restart.clean (arrange f v c))).2.1) e c f.label f.rows s := by
  have y := g.board (x:=f) b
  rw [g.rows_first] at y
  exact ⟨g.label,fun i => (g.row i).symm,muted (f:=(arrange f v c).1) mk y⟩

theorem survives {j : Fin n} (o : Maps τ a e) (mk : Restart.Marks τ c)
    (b : j ∈ Set.range a.leg) : ∃ i : Fin m, e i = j ∧ c i.val = 0 := by
  obtain ⟨k,rfl⟩ := b
  refine ⟨_,o.pair k,?_⟩
  rw [mk,ite_eq_right (show ¬dummyRow τ _ from real_active τ ⟨_,rfl⟩)]


end NR15.Contact
