import NR15.Flag.AuxRead

/-! Receipts determine all ordered columns. They need not use
the same proof of the priority, nor the same tags. -/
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

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}


variable {j : Cells d → ℕ} {j' : Cells d' → ℕ}
    (op : Congruent d d' e σ)
    (l : Paired z k z' k' σ)
    (sides : ∀ i, coords d i ∈ zone F (grove R k))
    (inj : Set.InjOn σ (grove R k))
    (id : ∀ i, j' (e i) = j i)
    (ok : Function.Injective j)


open Bundle
variable {C : Ledger F N L} {C' : Ledger F M L'}
  {G : Finset (Cells d)} {G' : Finset (Cells d')}
  {X X' : Packet} {Y₀ Y₁ : Block F} {n n' B B' : ℕ}
  {g₀ : ↥(NR15.Flag.Ordered.TF.Children z k) → ℕ}
  {g₁ : ↥(NR15.Flag.Ordered.TF.Children z' k') → ℕ}
  {tag : L → ℕ} {tag' : L' → ℕ}
  (r : Receipt d q j G X Y₀ n B g₀ tag C)
  (t : Receipt d' q' j' G' X' Y₁ n' B' g₁ tag' C')

include op l sides inj id ok r t in
theorem output_cloned (y : Y₁.1.1 = Y₀.1.1)
    (h : Bundle.active Y₁ false = Bundle.active Y₀ false) :
    Cloned σ C C' := by
  refine ⟨r.keep.len.symm.trans ((congrArg Prod.fst y.symm).trans t.keep.len),?_⟩
  intro i k m
  funext b
  let φ := coord F b
  obtain ⟨z,v,w⟩ := common_input op l sides inj id ok φ
  have e := t.shows _ _ _ w k (Or.inl rfl)
  have e₀ := r.shows _ _ _ v i (Or.inl rfl)
  rw [h,← m,Bundle.name,y] at e
  exact e.symm.trans e₀

theorem output_receipt {σ₀ : Roster.Sheet F} {n h₀ h₁ : ℕ}
    {μ μ' : Mem ℕ} {A₀ A₁ : TagTree.Array} :
    let p := emit (delivery σ₀ n h₀,μ,A₀)
    let p' := emit (delivery σ₀ n h₁,μ',A₁)
    p'.1.1 = p.1.1 ∧ Bundle.active p' false = Bundle.active p false :=
  ⟨rfl,rfl⟩

end NR15.Flag.Aux
