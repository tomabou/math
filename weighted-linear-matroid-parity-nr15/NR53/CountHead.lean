import NR53.PileCount
import NR53.CollectWalk

/-! Exactly one pivot record is spent when opening a nonempty part,
including a unary part with the same pivot as its parent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}

def scoreAt (z : Layer F) (i : Fin n) :=
  Pile.leads (z.2.2 i.val) i.val (z.1.2.1 i.val)

def mass (n : ℕ) (z : Layer F) := ∑ i : Fin n, scoreAt z i

theorem score_zero (i : Fin n) (w : (z.2.2 i.val).2.1 = 0) : scoreAt z i = 0 :=
  Pile.no_lead w

theorem AtHead.spent (m : AtHead z a p h S j d t) (i : Fin n) :
    scoreAt (kids z) i + scoreAt (tail z) i + (if i = j then 1 else 0) = scoreAt z i := by
  have v : i.val < z.1.1.1 := m.size.symm ▸ i.isLt
  by_cases b : a i = j
  · have w := (m.mask _).mpr b
    have g : z.1.2.1 i.val = pivot z := by rw [m.head i (m.here b),b,m.chosen]
    have l : 0 < (z.2.2 i.val).2.1 := by
      rw [(m.old i (m.here b)).height]; exact m.points.exists_at _ b
    rw [score_zero (z:=tail z) i (by simp [tail,isolate,w,tab_in _ _ v,blankPile]),add_zero,
      scoreAt,scoreAt,Pile.leads_pop l i.val]
    simp only [kids,tab_in _ _ v,w,↓reduceIte,g]
    simp [m.chosen,eq_comm,Fin.val_inj]
  · have g : area z (pivot z) i.val = false := Bool.eq_false_iff.mpr (mt (m.mask i).mp b)
    have e : i ≠ j := by rintro rfl; exact b m.fixed
    rw [score_zero (z:=kids z) i (by simp [kids,g,tab_in _ _ v,blankPile])]
    simp [scoreAt,tail,isolate,g,tab_in _ _ v,e]

theorem AtHead.sum (m : AtHead z a p h S j d t) :
    mass n (kids z) + mass n (tail z) + 1 = mass n z := by
  have w := sum_congr (s₁:=univ) rfl (fun i _ => m.spent i)
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,mass] using w

end NR53.Phys.Reader.Collect
