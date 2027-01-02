import NR15.Flag.AuxOutput

/-! Stable real labels of slots. Numerical equality of a stored
tree implies equality of the decoded finite support, even when
the two certificates used different time allowances. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open Bundle
variable {C : Ledger F N L} {C' : Ledger F M L'}
  {tag : L → ℕ} {tag' : L' → ℕ}

def Agreed (tag : L → ℕ) (tag' : L' → ℕ)
    (C : Ledger F N L) (C' : Ledger F M L') :=
  ∀ (i : Fin C.n) (j : Fin C'.n), i.val = j.val →
    (C'.marks j).image tag' = (C.marks i).image tag

theorem same_support {A₀ : TagTree.Array} {n₀ n₁ t k₀ k₁ : ℕ}
    {S T : Finset ℕ}
    (v : TagTree.Valid A₀ n₀ t S k₀) (w : TagTree.Valid A₀ n₁ t T k₁) : S = T :=
  (v.read (le_max_left _ k₁)).1.symm.trans (w.read (le_max_right k₀ _)).1

theorem agreed {u v : Packet} {A₀ : TagTree.Array} {n₀ n₁ k₀ k₁ : ℕ}
    (t : token u = token v)
    (r : Resides C u tag A₀ n₀ k₀)
    (s : Resides C' v tag' A₀ n₁ k₁) :
    Agreed tag tag' C C' := by
  intro i j e
  have p := r.trace i
  rw [t,e] at p
  exact same_support (s.trace j) p

theorem Agreed.slot {σ : Fin N → Fin M} (v : Agreed tag tag' C C')
    (h : Cloned σ C C') (i : C.Slot) :
    (C'.issues (translate h i)).image tag' = (C.issues i).image tag := by
  cases i with
  | none => simp [translate,Ledger.issues,NR15.Flag.Ordered.extra]
  | some j => exact v j (finCongr h.width j) rfl

end NR15.Flag.Aux
