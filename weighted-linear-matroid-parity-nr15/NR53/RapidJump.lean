import NR53.RapidGate
import NR53.RapidUpdate

/-! Aggregate price, pile, and coefficient changes from two endpoints of an interval of frames. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Rapid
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
variable {w : Layer F} {l q m : ℕ}

def distance (z : Layer F) (q : ℕ) :=
  let h := z.2.2 (pivot z)
  Pile.total h - Pile.total (Pile.sliceAt h q)

def jump (z : Layer F) (q : ℕ) : Layer F :=
  ((z.1.1,tab 0 z.1.1.1 (fun i =>
    if band z i then Pile.lastPin (z.2.2 i) (pivot z) q else 0),z.1.2.2),
    tab 0 z.1.1.1 (fun i => if band z i then z.2.1 i + adjust i (pivot z) (distance z q) else 0),
    tab (blankPile F) z.1.1.1 (fun i => if band z i then Pile.sliceAt (z.2.2 i) q else blankPile F))

def merged (z : Layer F) (q : ℕ) : Line F :=
  let j := pivot z
  let l := distance z q
  ((j,(fun _ => 0),z.2.1 j-l,l,band z),tab 0 z.1.1.1 fun i =>
    if band z i then
      Pile.factor (z.2.2 i) - Pile.factor (Pile.sliceAt (z.2.2 i) q) + (if i = j then 1 else 0)
    else 0)

theorem Good.dist_one (g : Good n z) (f : Focus z) :
    distance z 1 = (z.2.2 (pivot z)).1 := by
  have v := band_info f.valid f.self
  have r : Pile.Sums (pivot z) (z.2.2 (pivot z)) := g.sums ⟨_,f.valid.trans_eq g.size⟩
  simp only [distance,Pile.slice_step,Pile.slice_zero,r.total_pop v.1,Nat.add_sub_cancel]

theorem Good.jump_one (g : Good n z) (f : Focus z) : jump z 1 = kids z := by
  simp only [jump,g.dist_one f]
  rfl

theorem Good.merged_one (g : Good n z) (f : Focus z) : merged z 1 = line z (pivot z) := by
  simp only [merged,g.dist_one f,line,column,band]
  congr 1
  funext i
  by_cases l : i < z.1.1.1
  · rw [tab_in _ _ l,tab_in _ _ l]
    by_cases u : area z (pivot z) i = true
    · simp only [u,ite_true]
      have r : Pile.Sums i (z.2.2 i) := g.sums ⟨i,l.trans_eq g.size⟩
      rw [Pile.slice_step,Pile.slice_zero,r.factor_pop (band_info l u).1,add_sub_cancel_left]
    simp [u]
  rw [tab_out _ _ (le_of_not_gt l),tab_out _ _ (le_of_not_gt l)]

end NR53.Phys.Reader.Collect.Rapid
