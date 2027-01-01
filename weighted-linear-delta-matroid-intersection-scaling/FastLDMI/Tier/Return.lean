import FastLDMI.Tier.Vertical

/-! # The physical matrix at a fully exposed orientation -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

variable {P₀ : Book V K} {d : Disk V K} {Y : Bin V K} {j₀ : U}

variable {u : Store V K} {c : V → Twig V K}


variable {X : Matrix V V K} {S : Finset V}

theorem graph_form (u : Iso M) (p : Projects M L) :
    ∃ X, Alt X ∧ M = screen L X := by
  obtain ⟨Z,z,b⟩ := u.factor p
  have a := Table.inBasis_alt z L⁻¹
  rw [Table.inBasis,Matrix.nonsing_inv_nonsing_inv _ (p.unit u)] at a
  exact ⟨_,alt_neg a,b.trans (by rw [screen,neg_neg,slide_basis (p.unit u)])⟩

theorem Represents.pivot (e : Represents (screen L X) B S) (u : IsUnit L.det) :
    Pivot B S X := by
  intro x
  let v : H V → K := Sum.elim x (B *ᵥ x)
  have m : On (graph univ B) v := (graph_horizontal ..).mpr rfl
  have k : On (graph univ (0 : Matrix V V K)) ((screen L X * turn K S) *ᵥ v) := by
    refine (e.2.on_iff _).mp ?_
    obtain ⟨y,t⟩ := m
    exact ⟨y,by rw [← mulVec_mulVec,t]⟩
  rw [graph_horizontal,zero_mulVec,← mulVec_mulVec,screen_zero u,turn_momentum,turn_position] at k
  exact k.symm

theorem pivot_unique {Z : Matrix V V K} (p : Pivot B S X) (a : Alt B)
    (b : Alt X) (q : Pivot B S Z) : X = Z := by
  have r := (p.symm a b).comp q
  rw [show S ∆ S = ∅ by simp] at r
  apply Matrix.ext_of_mulVec_single
  intro i
  exact (show Z *ᵥ _ = X *ᵥ _ from by
    have g := r (Star.unitVec K i)
    simp at g
    exact g).symm

theorem Represents.witness (e : Represents (slide L * M) B S) (f : Free All M) :
    ∃ X, Alt X ∧ Pivot B S X ∧ slide L * M = screen (zBlock M) X := by
  have p := (projects_of_free f).slide_left L
  obtain ⟨X,b,w⟩ := graph_form e.1 p
  have u := p.unit e.1
  rw [w] at e
  exact ⟨X,b,e.pivot u,w⟩

theorem Represents.restored (e : Represents (slide L * M) B S)
    (f : Free All M) (a : Alt B) (p : Pivot B S X) :
    slide L * M = screen (zBlock M) X := by
  obtain ⟨Z,z,q,y⟩ := e.witness f
  rw [y,pivot_unique q a z p]

end
end FastLDMI.Tier
