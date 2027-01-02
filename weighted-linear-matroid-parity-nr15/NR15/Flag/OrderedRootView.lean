import NR15.Flag.OrderedPitch
import NR15.Flag.OrderedProbe

/-! The final candidate table is recovered from the global
physical contacts, including contacts with the live units. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags NR15.Tier.Tree
open NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {Q : H → Tagged F (Fin n) (Fin p)}
  [DecidableEq H] [Fintype (Pillar R f)]
  (q : Source A w J S τ C s z)
  (c : Branched.Chart A w J S L z R P f m g)
  (unique : NoNeutral A w L J S)


namespace Row
variable (d : Pillar R f → Ledger F n (Fin p))


def whereAt : Keys d → H
  | .inl (.inl i) => R.ofAxis i
  | .inl (.inr i) => i.val
  | .inr ⟨i,_⟩ => i.val

def priceAt (z : Depot F) : Keys d → ℤ
  | .inl (.inl i) => z.1.1.2 i.val
  | .inl (.inr i) => z.1.1.2 (base R f i).val
  | .inr ⟨_,none⟩ => 0
  | .inr ⟨i,some j⟩ => (d i).price j

variable {d} (t : Registered q c Q) (h₀ : Valid d Q z)
    {V : Type} [AddCommGroup V] [Module F V] {B : Wedge.Form F V}
    {E : (Fin n → F) →ₗ[F] V} (a : Shadow.Remote B E R)

include h₀ t in
theorem cells (u : Keys d) (i : Fin n) (e : value d u i ≠ 0) :
    R.ofAxis i = whereAt d u ∧ z.1.1.2 i.val = priceAt d z u := by
  have p (j : Fin n) (t : axis F j i ≠ 0) : i = j :=
    by_contradiction fun h => t (by simp [axis,h])
  rcases u with (j|j)|⟨j,_|k⟩
  · have u := p j e
    subst i
    exact ⟨rfl,rfl⟩
  · have u := p (base R f j) e
    subst i
    exact ⟨R.own _,rfl⟩
  · exact (e rfl).elim
  exact ⟨(Ledger.inside (c.stack.saved.shape paint_odd) (Calendar.labels t).1.forgetful
    (h₀ j) k i e).1,(h₀ j).prices k i e⟩

include h₀ t a in
theorem read (u v : Keys d) :
    contact d z u v =
      if whereAt d u = whereAt d v ∨ priceAt d z u + priceAt d z v ≠ 0 then 0
      else B.val (E (value d u)) (E (value d v)) := by
  let X := value d u
  let Y := value d v
  let P := whereAt d u = whereAt d v ∨ priceAt d z u + priceAt d z v ≠ 0
  let A := matrixForm (trimmed D z.1.1.2).form
  have at_axis (i j : Fin n) (p : X i ≠ 0) (q : Y j ≠ 0) :
      A.val (axis F i) (axis F j) = if P then 0 else B.val (E (axis F i)) (E (axis F j)) := by
    obtain ⟨ai,pi⟩ := cells _ _ t h₀ u i p
    obtain ⟨aj,pj⟩ := cells _ _ t h₀ v j q
    unfold A
    rw [matrix_at,trim_at,pi,pj]
    by_cases n : whereAt d u = whereAt d v
    · rw [c.stack.clean i j (ai.trans (n.trans aj.symm)),ite_self,ite_eq_left (Or.inl n)]
    have k : R.ofAxis i ≠ R.ofAxis j := by rwa [ai,aj]
    simp [a i j k,P,n]
  change A.val X Y = if P then _ else B.val (E X) (E Y)
  rw [← Hubs.columns X,← Hubs.columns Y]
  simp only [map_sum,LinearMap.sum_apply]
  split
  next h =>
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro i _
    by_cases r : X i = 0
    · simp [r]
    by_cases s : Y j = 0
    · simp [s]
    simp [map_smul,at_axis _ _ r s,h]
  next h =>
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    by_cases r : X i = 0
    · simp [r]
    by_cases s : Y j = 0
    · simp [s]
    simp [map_smul,at_axis _ _ r s,h]

end Row
end NR15.Flag.Ordered
