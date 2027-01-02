import NR53.CountHead
import NR53.PileCount
import NR53.FoldRead

/-! Local accounting at the head of a forest. The only free step is an extension of a child on exactly the same domain. -/
set_option autoImplicit false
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
open Spin.Fold
variable {xs ys zs : List (Slip F (Fin n))}

def runsAt (z : Layer F) (i : Fin n) :=
  Pile.streaks (z.2.2 i.val) i.val (z.1.2.1 i.val)
def fundsAt (z : Layer F) (i : Fin n) :=
  Pile.tokens (z.2.2 i.val) i.val (z.1.2.1 i.val)
def runs (n : ℕ) (z : Layer F) := ∑ i : Fin n, runsAt z i
def funds (n : ℕ) (z : Layer F) := ∑ i : Fin n, fundsAt z i

theorem funds_runs (n : ℕ) (z : Layer F) : funds n z ≤ runs n z + n := by
  have a (i : Fin n) (_ : i ∈ univ) : fundsAt z i ≤ runsAt z i + 1 := Pile.tokens_le _ _ _
  simpa [funds,runs,sum_add_distrib] using sum_le_sum a

theorem runs_mass (n : ℕ) (z : Layer F) : runs n z ≤ mass n z :=
  sum_le_sum (fun _ _ => Pile.runs_le _ _ _)

theorem funds_zero (i : Fin n) (w : (z.2.2 i.val).2.1 = 0) : fundsAt z i = 0 :=
  Pile.tokens_zero w

theorem AtHead.spare (m : AtHead z a p h S j d t) (i : Fin n) :
    fundsAt (kids z) i + fundsAt (tail z) i ≤ fundsAt z i ∧
    (fundsAt (kids z) i + fundsAt (tail z) i = fundsAt z i →
      a i = j → 0 < (d.old i).2.1 ∧ (d.pin i = i → j = i)) := by
  have v : i.val < z.1.1.1 := m.size.symm ▸ i.isLt
  by_cases b : a i = j
  · have w := (m.mask _).mpr b
    have g : z.1.2.1 i.val = pivot z := by rw [m.head i (m.here b),b,m.chosen]
    have l : 0 < (z.2.2 i.val).2.1 := by
      rw [(m.old i (m.here b)).height]; exact m.points.exists_at _ b
    rw [funds_zero (z:=tail z) i (by simp [tail,isolate,w,tab_in _ _ v,blankPile]),add_zero,
      fundsAt,fundsAt]
    simp only [kids,tab_in _ _ v,w,↓reduceIte,g]
    refine ⟨(Pile.tokens_pop l _ _).1,?_⟩
    intro e _
    obtain ⟨r,y⟩ := (Pile.tokens_pop l _ _).2 e
    refine ⟨?_,fun f => Fin.ext ?_⟩
    · rw [(m.points.from_old i b).height,Pile.pop,← (m.old _ (m.here b)).height]
      exact r
    rw [← m.chosen]
    exact y (by rw [m.tip b,m.points.head i b,f])
  · have g : area z (pivot z) i.val = false := Bool.eq_false_iff.mpr (mt (m.mask i).mp b)
    rw [funds_zero (z:=kids z) i (by simp [kids,g,tab_in _ _ v,blankPile])]
    simp [fundsAt,tail,isolate,g,tab_in _ _ v,b]

end NR53.Phys.Reader.Collect
