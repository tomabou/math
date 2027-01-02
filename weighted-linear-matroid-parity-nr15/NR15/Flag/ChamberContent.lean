import NR15.Flag.ChamberBase
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Chamber
open NR53 NR53.Phys NR53.Front NR53.Phys.Bands Finset Module NR15.Run
open NR15.Root NR15.Tier NR15.Flag.Ordered NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n k t K M r h J S L : ℕ} {U : Type}
    {x : Cabinet F} {Y : Publication F N (Fin m)}
    {τ : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {A : Matrix (Fin N) (Fin N) F} {alt : NR53.Skew.Alt A}
    {p : Level.Sound N x} {q : Fold.Slot x} {δ : ℝ}

variable {a b : Cell F N m} {c d : Bool} {G : Grid F}
    {i : Fin N} {j : ℕ} {v : Fin N → F}
    {Ψ : ℕ → Dual F (Fin N → F)}

def Cell.row (a : Cell F N m) (E : Pullback F N) := E a.level ∘ a.physical
def Cell.arm (a : Cell F N m) (E : Pullback F N) := E a.level ∘ a.value
def Cell.key (a : Cell F N m) (j : Fin a.data.n) := Bundle.name a.packet j.val

theorem physical (e : i ∈ Level.cell x a.level a.pivot) (h : Beam.want s c i) :
    content x E s uid a c (uid i) (a.row E i) :=
  .inl ⟨i,e,rfl,h,rfl⟩

theorem arm (g : Live x Y s a) {k : Fin a.data.n}
    (h : c = false ∨ a.data.tint k = 1) :
    content x E s uid a c (a.key k) (a.arm E k) := by
  have f : Bundle.wanted a.packet c k.val := by
    rcases h with v|v
    · exact .inl v
    right
    rw [g.stores.color,TF.tone] at v
    split at v
    · assumption
    norm_num at v
  exact .inr ⟨Bundle.mem_pool.mpr ⟨_,k.isLt.trans_eq g.stores.len.symm,f,rfl⟩,
    Crossing.lookup_at g.stores _ k⟩

theorem classify (g : Live x Y s a) (w : content x E s uid a c j v) :
    (∃ i ∈ Level.cell x a.level a.pivot, uid i = j ∧ Beam.want s c i ∧ a.row E i = v) ∨
    ∃ i : Fin a.data.n, a.key i = j ∧ (c = false ∨ a.data.tint i = 1) ∧ a.arm E i = v := by
  rcases w with h|⟨h,u⟩
  · exact .inl h
  obtain ⟨l,f,y,rfl⟩ := Bundle.mem_pool.mp h
  let i : Fin a.data.n := ⟨l,f.trans_eq g.stores.len⟩
  refine .inr ⟨i,rfl,?_,?_⟩
  · rcases y with e|e
    · exact .inl e
    right
    rw [g.stores.color,TF.tone,show Bundle.black a.packet i.val = true from e]
    rfl
  exact (Crossing.lookup_at g.stores (a.arm E) i).symm.trans u

theorem emits.row (m : emits x E s uid p Ψ q d G a) (w : i ∈ Level.cell x a.level a.pivot) :
    Torch.Emits p Ψ q d G (uid i) (a.row E i) := m _ _ (physical w (.inl rfl))

theorem emits.arm (m : emits x E s uid p Ψ q d G a)
    (g : Live x Y s a) (l : Fin a.data.n) :
    Torch.Emits p Ψ q d G (a.key l) (a.arm E l) :=
  m _ _ (Chamber.arm g (.inl rfl))

end NR15.Flag.Aux.Chamber
