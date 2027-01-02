import NR53.InitLabPeriodRenewLive
import NR53.InitLabPeriodSaves
import NR53.TieLabStockBranch

/-! At a protected real cut, the sole external pointer is the saved slot head at the marked depth. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Restart
variable {Ω : Form F (Fin n → F)} {i₂ : Fin n} {u₀ : Mem F} {i₀ : ↥S}
namespace Bound
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {τ₁ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n}
variable {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ V}
    {pieces : V → FamilyOut F (Fin n)}
    {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {e₀ : ↥(chosen r a₁.2) → Fin n}
    {t₁ : Palette n m} {val₀ : Mem ℕ} {Y₁ : Tableau F}
variable {z₀ : Depot F} {stepCount : ℕ} {ρ₀ : Fin n → ℕ}
    {k₁ : Fin n} {h₁ h₂ g₁ g₂ : Pile F} {π₁ π₂ : ℤ} {a₂ : Bool}
    {u g : Fin n → Pile F} {v₁ : Fin n → Fin n → F}
    {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}
variable {rank t' j₀ : ℕ} {y' : Cabinet F}
  {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' V'}
  {pieces' : V' → FamilyOut F (Fin n)}
  {ℓ : Layout m S n}

variable {s₀ : Slim.Start F} {a₀ : Reading F}

def compact (c : Stock F) (z : Slim.Start F) : Stock F :=
  (c.1,c.2.1,thaw z c.mark)

structure Preserves (n : ℕ) (c : Stock F) (s : Slim.Start F) : Prop where
  used : IndexStack.used (compact c s).2.2 = IndexStack.used c.2.2
  heads : ∀ i : Fin n, c.virtual i.val ≠ true →
    (compact c s).saved i.val = c.saved i.val

theorem preserves (p : Prior n N c (Branched.start a₀.1.1 0) y)
    (e : a₀.size = n) (v : Window.Access a₀ s₀) (b : c.2.2 = a₀.1.2) :
    Preserves n c s₀ := by
  constructor
  · rw [b,v.stack]
    change {i | 0 < i ∧ i < (cold s₀ c.mark).1} = _
    rw [cold_size]
    rfl
  intro i l
  have m := p.height i l
  have q : i.val < s₀.1.1.1.1.width := i.isLt.trans_eq (e.symm.trans v.size)
  have f : c.mark i.val ≤ Fast.depth s₀.1.1.1.1 i.val s₀.1.1.1.1.count :=
    m.trans_eq (v.level q)
  unfold Stock.saved
  change ((c.1.2.1,c.1.1.2),((cold s₀ c.mark).2 i.val (c.mark i.val)).head,Stock.oldBook s₀) = _
  rw [cold_head v.fits q f,b,v.stack]
  rfl

theorem capacity (g : Preserves n c s₀)
    (e : Stops c α₀ γ s π H u j L) (v : j ∈ L) :
    Stops (compact c s₀) α₀ γ s π H u j L := by
  cases e with
  | pair w x => exact .pair w x
  | hidden w m l r => exact .hidden w m l r
  | kept w m l z =>
    obtain ⟨p,u,A,b⟩ := z
    refine .kept w m l ⟨_,_,A,b.pos,b.level,b.cells,b.history,b.tags,?_⟩
    rw [g.used,g.heads j (m j v)]
    exact b.slot

end Bound

end NR53.Branched.Rescan.Period
