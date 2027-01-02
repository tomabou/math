import NR15.Tier.FoldHistory
/-! A black by full-width rectangle determines every separation
entry, even if the black address is the second one. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

variable {K : Grid F}

structure Reads (x : Cabinet F) (C : Square F n) (K : Grid F) : Prop where
  outer : ∀ i j : Fin n, ink x i → Level.label x i.val 0 ≠ Level.label x j.val 0 →
    K i.val j.val = C i j
  inner : ∀ d i j, ink x i → Apart x d i j → K i.val j.val = trace x C (d+1) i j

theorem edge_row (h : ∃ Y, B i j = shade x Y i j ∧ B j i = shade x Y j i)
    (u : ink x i → K i.val j.val = B i j) (w : ink x j → K j.val i.val = B j i) :
    edgeAt (Level.count x) K i.val j.val = B i j := by
  obtain ⟨Y,a,b⟩ := h
  by_cases s : ink x i
  · exact (ite_eq_left s).trans (u s)
  rw [edgeAt,ite_eq_right s]
  by_cases t : ink x j
  · rw [ite_eq_left t,w t,b,zero_sub,← shade_neg,a]
  rw [ite_eq_right t,a,shade,Matrix.of_apply,ite_eq_right s,ite_eq_right t]

theorem Apart.swap (u : Apart x d i j) : Apart x d j i :=
  ⟨⟨u.1.2.1,u.1.1,u.1.2.2.symm⟩,Ne.symm u.2⟩

theorem Reads.full (u : Reads x C K) (m : Physical x C) : Full n x K := by
  constructor
  · intro i j h
    obtain ⟨Y,a⟩ := m.root
    rw [← m.outer i j h]
    exact edge_row ⟨Y,congrArg (fun M => M i j) a,congrArg (fun M => M j i) a⟩
      (fun v => u.outer _ _ v h) (fun v => u.outer _ _ v (Ne.symm h))
  intro d i j a b e g
  have r : Apart x d i j := ⟨⟨a,b,e⟩,g⟩
  rw [← (m.inner _ _ _ r).2]
  exact edge_row (m.lower _ _ _ r.1)
    (fun v => u.inner _ _ _ v r) (fun v => u.inner _ _ _ v r.swap)

def fetch (b : ℕ) (g : Grid F) (i j : ℕ) :=
  if i < b then (if j < b then 0 else g (i+1) (j+1))
  else if j < b then -g (j+1) (i+1) else 0

theorem fetch_eq {c : Fin n → F}
    (u : Uncut.Depicts (Level.count x) C c K) (i j : Fin n) :
    fetch (Level.count x) K i.val j.val = shade x C i j := by
  simp only [fetch,shade,Matrix.of_apply,ink]
  split_ifs <;> first | rfl | rw [u.value _ _ (by assumption)]

end Wave
end NR15.Tier.Fold
