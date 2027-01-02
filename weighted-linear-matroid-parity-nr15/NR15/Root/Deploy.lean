import NR15.Root.Arms
import NR15.Root.Output

/-! Top response family in a prepared numerical frame. -/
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


structure Deployed [DecidableEq H] [Fintype (Pillar R f)]
    (q : Source A w J S τ C s z) (c : Branched.Chart A w J S L z R P f m g)
    (raw : Pillar R f → Selection p → Channel F (Fin n)) : Prop where
  pure : Pure R f (evalAt n z.1.1.2) (Front.paint n (start z 0).1.1)
      (pairFee J w) (position q c) raw
  evaluation : Slots.Evaluation (position q c) raw
    (fun T => contract (scalar D z m g T)) A w L J S
  named : ∃ Q, Exact C τ (Sum.inl : Fin p → Ordinary.Name p S) (pairFee J w) R
      (fun i => z.2 i.val) P (others R f) Q ∧ Determined Q (others R f) ∧
      Canonical Q P (position q c) raw

theorem deploy [DecidableEq H] [Fintype (Pillar R f)]
    (q : Source A w J S τ C s z) (c : Branched.Chart A w J S L z R P f m g)
    (unique : NoNeutral A w L J S) : ∃ raw, Deployed q c raw := by
  obtain ⟨Q,t,d⟩ := sharp (q.raw c)
  have all (i : Pillar R f) (K : Selection p) (a : ∀ j ∈ K, position q c j = i) :
      ∃ y, Value Q i.val K y := by
    obtain ⟨w,x,b,y,v⟩ := t.all i.val i.property K fun _ e => congrArg Subtype.val (a _ e)
    exact ⟨y,w,b,x,v⟩
  obtain ⟨raw,v⟩ := canonical (c.stack.saved.shape paint_odd) d t.forgetful all t.account
  exact ⟨raw,pure q c t v unique,evaluation q c t v.local_on,Q,t,d,v⟩

section
open NR15.Digit Classical
variable {u : Stage F} {z' : Frame F}

theorem frame (a : Opened u.array.matrix u.charge (u.read z') z') :
    let X := u.read z'
    let w := markedCost u.charge X.marks
    let z := z'.1.2.2.1.1
    ∃ (n : ℕ) (U H : Type) (_ : Fintype U) (_ : Fintype H) (D : Family F (Fin n) U)
      (R : Hubs D H) (P : H → FamilyOut F (Fin n)) (f : Fin n → Prop) (m : Fin n → Fin n)
      (g : ↥X.live → Fin n) (τ : Reprice.Task (Ordinary.Name u.pairs X.live) n)
      (C : Matrix (Fin n) (Fin n) F) (s : Fin n → ℤ)
      (q : Source u.array.matrix w X.chosen X.live τ C s z)
      (c : Branched.Chart u.array.matrix w X.chosen X.live X.dual z R P f m g)
      (raw : Pillar R f → Selection u.pairs → Channel F (Fin n)), Deployed q c raw := by
  obtain ⟨n,τ,C,s,q,_⟩ := a.full.shared
  obtain ⟨N,U,H,u',h,D,R,P,f,m,g,c⟩ := a.full.ready
  have y : N = n := c.length.symm.trans q.filed.length
  subst N
  exact ⟨n,U,H,u',h,D,R,P,f,m,g,τ,C,s,q,c,deploy q c a.unique⟩

end
end NR15.Root.Tags
