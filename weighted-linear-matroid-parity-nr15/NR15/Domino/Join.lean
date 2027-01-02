import NR15.Domino.Wires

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


theorem Port.join {y : Branched.Sheet F} {e : Fin (size (sent y)) ↪ Fin n}
    (v : Port y a J K T C e) (h : T ⊆ S) (q : Lines (sent y) (a.restrict h) e)
    {b : Layout p T m} (t : (resume y).1.1.1.1.1.1.1 = m) (u : Names b (resume y).1.2.2) :
    ∃ e', Wires y a b (J ∆ K) e' := by
  have k := t.symm.trans (shape y).1
  subst m
  rw [newNames] at u
  obtain ⟨a',g,s,l⟩ := q
  cases namesUnique g u
  refine ⟨e,v.rename.back,v.rename.outputs.loc,s,
    fun i => ⟨⟨i.val,h i.property⟩,rfl,l i⟩,?_,?_⟩
  · intro i r
    have y' := v.rename.outputs.color i
    have k : e i ∉ (a.used (J ∆ K) T).reverse := fun f => r (List.mem_reverse.mp f)
    rw [switched,if_neg k] at y'
    rw [(shape y).2]
    exact (v.colors _).symm.trans y'
  · intro Z π g d
    rw [(shape y).2]
    exact v.updates g d


end NR15.Contact
