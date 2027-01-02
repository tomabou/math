import NR15.Root.Weight

/-! A homogeneous candidate family gives an explicitly bipartite table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tags
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {Q : H → Tagged F (Fin n) (Fin p)}


variable [DecidableEq H] [Fintype (Pillar R f)]
  {Y : Pillar R f → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {o u : ∀ i,Y i} {rank : ∀ i,Y i → ℕ}
  {label : ∀ i, Y i → Selection p} {v : ∀ i, Y i → Fin n → F}
  {owner : Fin p → Pillar R f} {raw : Pillar R f → Selection p → Channel F (Fin n)}

def tint (z : Depot F) (j : Fin n) := decide (Front.paint n (start z 0).1.1 j = 1)

theorem tint_grade (c : Branched.Chart A w J S L z R P f m g) :
    Graded (trimmed D z.1.1.2).B (tint z) Bool.not := by
  intro i j e
  rw [trim_at] at e
  split at e
  · have k := c.stack.root.data.color i j e
    unfold tint Front.paint
    rw [k]
    split <;> simp_all
  exact (e rfl).elim

theorem vector_grade (γ : Fin n → Bool) (θ : ∀ i,Y i → Bool)
    (h : ∀ i y, MonoRow γ (θ i y) (v i y)) :
    ∃ χ : Board.Plain (Fin n) Y → Bool, ∀ k, MonoRow γ (χ k)
      (Board.vectors (fun i => axis F (base R f i)) v k) := by
  have atom (j : Fin n) : MonoRow γ (γ j) (axis F j) := by
    intro i e
    by_cases t : i = j
    · exact t ▸ rfl
    exact (e (by simp [axis,t])).elim
  refine ⟨Sum.elim (Sum.elim γ (γ ∘ base R f)) (fun k => θ k.1 k.2),?_⟩
  rintro ((k|k)|⟨i,y⟩)
  · exact atom k
  · exact atom _
  exact h i y

theorem color_table (c : Branched.Chart A w J S L z R P f m g)
    (h : ∀ i y, ∃ b, MonoRow (tint z) b (v i y)) :
    ∃ χ, Graded (table z v) χ Bool.not := by
  choose θ ht using h
  obtain ⟨χ,k⟩ := vector_grade _ θ ht
  refine ⟨χ,?_⟩
  intro i j e
  have t := ((k j).through (D:=trimmed D z.1.1.2) (tint_grade c) (fun q => Bool.not_not q))
  have u := (k i).cross t e
  simp [u]

theorem Pure.mono {price : Fin n → ℤ} {fee : Fin p → ℤ}
    (a : Pure R f price (Front.paint n (start z 0).1.1) fee owner raw) (i) (y : Y i) :
    ∃ b, MonoRow (tint z) b (exactArms raw label i y) := by
  obtain ⟨s,h⟩ := a.color i (label i y)
  exact ⟨decide (s = 1),fun j m => by rw [tint,(h j m).2]⟩

end NR15.Root.Tags
