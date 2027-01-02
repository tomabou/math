import NR15.Root.HighLights

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glow
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge
variable {F U H : Type} [Field F] [DecidableEq F] {n p r e v : ℕ} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {d : Gap (Fin n)}
  {z : Depot F} {s : Search.Labels} {a : Mem ℕ}
  {L : Prices r e} {A : Mat F r p} {w : Fin p → ℤ} {B : Selection p} {S : Selection r}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {G : Locations r e v} {u : Fin v → ℕ}
  {live : Mem Bool} {strength names : Mem ℕ}


open NR15.Ridge
variable {K : Type} {α : Halo (Fin n) K} {M Q : ℕ} {φ : Set (Fin n) → ℕ}

theorem Bright.cost (b : Bright α (start z M)) (k : z.1.1.1.1.1 = n)
    (v : Branched.Ready A w B S (Ordinary.shift L M) z)
    (h : ∀ i, TrueDepth (piles n (start z M) i))
    (l : α.Limited φ Q) (i : Fin n) :
    Meter.value φ (deck n (start (moved z M) 0)) i ≤ Meter.value φ (deck n (start z M)) i +
      2*M * Q := by
  obtain ⟨n',U',H',un,hg,D',R',P',f',m',g',c⟩ := v
  have eq : n' = n := c.length.symm.trans k
  subst n'
  exact (b.sound (c.stacked M).root.data).fare (Front.walk (c.stacked M)) h l i

theorem closed {y : Cabinet F} {x : Mem ℕ}
    (c : Chart A w B S L (close y x) R P f m g)
    (k : Respects d y) : Respects d (start (close y x) 0) := by
  refine ⟨k.same,?_⟩
  intro i j h
  have v : D.B i j ≠ 0 := by rwa [←(printed c.stack.root.data).2]
  have eq (i : Fin n) (e : ¬f i) : zeroTips y i.val = y.1.1.1.2 i.val := by
    have b : InputOK R y.1.1.1.1 := c.stack.root.data
    rw [zeroTips,b.length,tab_in _ _ i.isLt,b.input,c.aux.gates.offGate _ e,ite_eq_left rfl]
  change d.val i j ≤ zeroTips y i.val + zeroTips y j.val
  rw [eq i (fun e => v (c.aux.gates.silent _ e _)),
    eq j (fun e => v (by rw [D.form.entry,c.aux.gates.silent _ e _,neg_zero]))]
  exact k.edge i j h

theorem Bright.far (b : Bright α (start z M)) (k : z.1.1.1.1.1 = n)
    (v : Branched.Ready A w B S (Ordinary.shift L M) z)
    (u : Feasible A w L B S) :
    Respects α.d (start (moved z M) 0) := by
  obtain ⟨n',U',H',un,hg,D',R',P',f',m',g',c⟩ := v
  have eq : n' = n := c.length.symm.trans k
  subst n'
  have t := Front.walk (c.stacked M)
  have q := (b.sound (c.stacked M).root.data).paid t
  obtain ⟨n',_,_,_,_,_,_,_,_,_,_,r⟩ := c.moved_ready u
  have y : (moved z M).1.1.1.1.1 = n := (congrArg Prod.fst t.finished.2.2).trans k
  have z' := r.length.symm.trans y
  subst n'
  exact closed r q

end Glow
end NR15.Root.High
