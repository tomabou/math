import NR15.Contact.Ports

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


theorem stamps {y : Request F} {f : Ordinary.Name p S × Bool ↪ Fin n}
    (o : Locates y.1 a f) (w : Fin p → ℤ) (J : Selection p) :
    ∃ b : Layout p S (size y), Names b (copy y).2.1 ∧
      (∀ j, pos y (a.leg j).val = (b.leg j).val) ∧
      ∀ j, pos y (a.unit j).val = (b.unit j).val := by
  obtain ⟨e,g,r⟩ := o.inside y.2.1.1.2.1
  obtain ⟨τ,u,_⟩ := renamed w J r
  have l := o.maps u
  refine ⟨layout τ,o.names g u,?_,?_⟩
  · intro i
    rw [← l.pair]
    exact g.pos _
  · intro i
    rw [← l.unit]
    exact g.pos _

theorem newNames (y : Branched.Sheet F) : (resume y).1.2.2 = (copy (sent y)).2.1 := by
  change (convert (refolded (copy (sent y)) (clips y))).2.2 = _
  rw [refolded_eq]
  rfl


end NR15.Contact
