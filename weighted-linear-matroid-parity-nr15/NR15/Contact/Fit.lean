import NR15.Contact.Port

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}

def Still (z : Depot F) (x : Tableau F) :=
  readable z.1.1.1.1.1 (Restart.normalized z x).1 = readable z.1.1.1.1.1 x

theorem parity {τ : Reprice.Task (Ordinary.Name p S) n} {q : Fin n → ℤ}
    (h : Filed τ C q z) (g : InSync (layout τ) C q x) (i : Fin n) :
    leafBits n x i = true ↔ i.val < z.1.1.1.1.2 := by
  have m : signs (leafBits n x) = signs (side (small n z.1.1.1.1.2)) :=
    g.axes.trans h.trace.paint.symm
  have a := congrFun m i
  rw [Restart.side_eq] at a
  simp only [signs,rowBits,decide_eq_true_eq] at a
  split at a <;> split at a <;> first | omega | tauto

theorem holds {x : Tableau F} (g : Holds A w L J S a d v l x) :
    BaseForm A J S a (readable n x) ∧ Flip.Encodes x.1 (readable n x) (leafBits n x) := by
  obtain ⟨C,s,h,u,_⟩ := g.form
  have j : leafBits n x = s := funext u.color
  rw [same_board u,j]
  exact ⟨h,u⟩

set_option maxHeartbeats 1700000 in
theorem fit {τ : Reprice.Task (Ordinary.Name p S) n} {q : Fin n → ℤ}
    (h : Filed τ C q z) (m : InSync (layout τ) C q x)
    (g : Holds A w L J S (layout τ) d v l x)
    (b : Holds A w L J S (layout τ) d v l (Restart.normalized z x).1)
    (a : Still z x) (k : Masks u K T) (t : Tight A w L J S K T) :
    ∃ B e, Port (sheet r p z v l u x) (layout τ) J K T B e := by
  unfold Still at a
  rw [h.length] at a
  obtain ⟨o,y⟩ := holds g
  obtain ⟨B,p₀,j,_⟩ := o.pivot g.cost t
  have run := g.names.valid g.mask k o y t
  have z₁ : Flip.Encodes (Restart.normalized z x).1.1 (readable n x) (leafBits n x) := by
    rw [← a]
    exact (holds b).2
  have r₀ := b.names.valid b.mask k o z₁ t
  have e₀ : Flip.Encodes (sent (sheet r p z v l u x)).2.1.1 B
      (switched (leafBits n x) ((layout τ).used (J ∆ K) T).reverse) := by
    rw [sent_eq,h.length]
    exact Flip.correct r₀ p₀ j.alt
  have c₀ : Locates (sent (sheet r p z v l u x)).1 ((layout τ).restrict t.sub)
      (injectName τ t.sub) := by
    rw [sent_eq]
    exact locates h b.names k t.sub
  obtain ⟨e,g₀⟩ := locate w K e₀ c₀
  refine ⟨B,e,?_,p₀,j.alt,parity h m,relabel g₀ _ rfl⟩
  change Flip.Correct (instruction (revision z.1.1.1.1.1 r p v l u x)) (readable n x)
    (leafBits n x) _
  rw [h.length]
  exact run


end NR15.Contact
