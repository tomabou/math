import NR53.InitLabPeriodGateOld
import NR53.GrebeReadySaved

/-! Carry one upper bound through every contraction and through each whole numerical unit of a middle period. -/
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

structure WindowBounds (n m rank d D t N : ℕ) (opt : ℕ × ℕ × Bool) : Prop where
  age : t < D+2
  depth : 5*D+2 ≤ d
  tags : m+n ≤ N
  room : 12*(n+1) ≤ N
  scan : d ≤ 100*(N+1)
  rows : rank ≤ N
  cap : rank ≤ opt.1^12

namespace WindowBounds
variable {rank : ℕ} (p₀ : WindowBounds n m rank d D t N opt)
include p₀

theorem restrict (h : k ≤ n) : WindowBounds k m rank d D t N opt :=
  ⟨p₀.age,p₀.depth,(Nat.add_le_add_left h m).trans p₀.tags,
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)).trans p₀.room,p₀.scan,p₀.rows,p₀.cap⟩

theorem step (h : t < D) : WindowBounds n m rank d D (t+2) N opt :=
  ⟨Nat.add_lt_add_right h 2,p₀.depth,p₀.tags,p₀.room,p₀.scan,p₀.rows,p₀.cap⟩

theorem launch {ρ₀ : Fin n → ℕ}
    (j : Stationed c b (ticket τ₁) D d H t N ρ₀ y₀ y)
    (v : Stock.Traceable R (others R g₀) y c
      (Mark.color (layout τ₁) root {i | c.virtual i.val = true} (leafPrice n (c.strip y)))
      b val₀ root Y₁)
    (nm : Names (layout τ₁) b)
    (see : Mark.Exposed (layout τ₁) root (Stock.scope R (others R g₀)) c)
    (a : Stock.Entrance (startHubs R y.1.1) y g₀ q₀ r a₁ e₀ b.2.2 opt)
    (s₀ : y.1.1.1.1.1.2 ≤ rank) :
    Stock.Stage R y c (Mark.color (layout τ₁) root {i | c.virtual i.val = true}
      (leafPrice n (c.strip y))) b val₀ root Y₁ g₀ q₀ r a₁ e₀ opt H N d ∧
    Stock.Background n N d rank c y :=
  Projection.ready j v nm see a p₀.age p₀.depth p₀.tags p₀.room p₀.scan s₀ p₀.rows

end WindowBounds
end Bound

end NR53.Branched.Rescan.Period
