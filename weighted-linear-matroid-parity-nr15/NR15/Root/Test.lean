import NR15.Root.Contraction

/-! The original labelled chart supplies the exact equality response,
including the signed real and singleton prices. -/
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
  {a b : ℤ} {x y : Ext F (Fin n → F)}


section
variable (q : Source A w J S τ C s z) (c : Branched.Chart A w J S L z R P f m g)
  (t : Exact C τ (Sum.inl : Fin p → Ordinary.Name p S) (pairFee J w) R (fun i => z.2 i.val) P (others R f) Q)
include q c t

theorem correct (sub : T ⊆ S)
    (u : Use Q (others R f) (J ∆ K) a b x y) :
    testAxes (matrixForm (trimmed D z.1.1.2).form) (axes m g T) y ≠ 0 ↔ Tight A w L J S K T := by
  have e : Join P (others R f) a b x y := t.forgetful ▸ u.join
  have c1 := c.stack.saved.shape paint_odd
  have exp := (e.bound (fun k _ => c1.real k)).1
  have val := (((fixed_grade (evalAt n z.1.1.2)
    (Front.paint n (start z 0).1.1) (axes m g T)).product exp).contract c.stack.root.priced).scalar.2
  have scal :
      testAxes (matrixForm (trimmed D z.1.1.2).form) (axes m g T) y =
        if (∑ i ∈ axes m g T, evalAt n z.1.1.2 i) + a = 0 then
          vac ((matrixForm D.form).C (fixedAxes F (axes m g T) * x)) else 0 := val
  have fee := (u.priced t.account.price t.account.dis).2
  rw [fee_sum,symmDiff_symmDiff_cancel_left] at fee
  have single := Source.unit_fee c T
  have price : (∑ i ∈ axes m g T, evalAt n z.1.1.2 i) + a = 0 ↔
      slack w L J S K T = 0 := by
    rw [slack_formula sub]
    omega
  have reg : NonsingularOn C (Drain.scope τ (Sum.inl : Fin p → Ordinary.Name p S) (J ∆ K) (axes m g T)) ↔ Completed A K T := by
    rw [q.scope c,q.base.test _ _ sub,symmDiff_symmDiff_cancel_left]
  rw [scal]
  constructor
  · intro v
    split at v
    · rename_i h
      exact ⟨reg.mp (t.test (q.flat c T) (w:=a) ⟨x,⟨b,y,u⟩,v⟩),sub,price.mp h⟩
    exact (v rfl).elim
  intro h
  rw [ite_eq_left (price.mpr h.exactCost)]
  apply t.converse (q.flat c T) _ u (reg.mpr h.basis)
  intro i v j _ e
  obtain ⟨i,_,rfl⟩ := member.mp v
  rw [(q.filed.named c i).1,τ.left] at e
  contradiction

end

def scalar (D : Family F (Fin n) U) (z : Depot F)
    (m : Fin n → Fin n) (g : ↥S → Fin n) (T : Selection r) :
    Channel F (Fin n) →ₗ[F] F :=
  if T ⊆ S then testAxes (matrixForm (trimmed D z.1.1.2).form) (axes m g T) else 0

section
variable [DecidableEq H] [Fintype ↥(others R f)]
  {raw : ↥(others R f) → Selection p → Channel F (Fin n)}
  (q : Source A w J S τ C s z) (c : Branched.Chart A w J S L z R P f m g)
  (t : Exact C τ (Sum.inl : Fin p → Ordinary.Name p S) (pairFee J w) R (fun i => z.2 i.val) P (others R f) Q)
include q c t

theorem evaluation (l : Local Q (fun i => ⟨Drain.pos R τ (Sum.inl : Fin p → Ordinary.Name p S) i,q.not_private c i⟩) raw) :
    Slots.Evaluation (fun i => ⟨Drain.pos R τ (Sum.inl : Fin p → Ordinary.Name p S) i,q.not_private c i⟩) raw
      (fun T => contract (scalar D z m g T)) A w L J S := by
  refine ⟨fun _ => separate _,?_⟩
  intro T K
  obtain ⟨a,b,x,u⟩ := l.collect (J ∆ K)
  unfold contract scalar
  split
  · rename_i sub
    exact correct q c t sub u
  rename_i ns
  exact ⟨fun v => (v rfl).elim,fun g => (ns g.sub).elim⟩

end
end NR15.Root.Tags
