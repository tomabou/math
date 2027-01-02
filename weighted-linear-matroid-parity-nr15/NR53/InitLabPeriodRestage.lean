import NR53.InitLabPeriodRestaged
import NR53.InitLabPeriodReentry

/-! The hubs from the written components supply both the active product of families and the next machine entrance. -/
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

set_option maxHeartbeats 650000 in
theorem Expanded.restaged (z : Expanded τ₁ x X root p P B Ω f G)
    (w : Launchpad x τ₁ b real root mask v X)
    (a : Restart.Marks τ₁ u₀) (g : UniformGate τ₁ x.rows)
    (m₁ : Marking x n mask len) (h : c.1.1.1 = n) (u : c.virtual = mask)
    (fix : ∀ i, root (root i) = root i)
    (enc : Flip.Encodes x.table.1 (topForm Ω B) (rowBits n x.rows))
    (un : X.uniform (tones n x.rows)) (last : X.Lasting ρ (tones n x.rows))
    (same : ∀ i ∈ X.zone, root i = ρ i)
    (hi : (chosen r a₁.2).Nonempty) (lim : 5*x.rows ≤ opt.1^12) :
    Restaged (a₁:=a₁) τ₁ (deposited n x mask len (Branched.start (Restart.depot x b u₀) 0))
      c b root x.table opt Ω P z.hubs (outputs f G) := by
  obtain ⟨e,j⟩ := z.framed w a g m₁ h u fix enc un last same
  unfold Bottom.shadesAt at e
  rw [z.root_name m₁] at e j
  exact ⟨z.at_root,z.meaning_join,z.staged a g m₁,
    z.entrance (a₁:=a₁) a g w.keys hi lim,j,e,z.root_name m₁,
    z.active.trans z.area,w.keys,z.gates,Subtype.val_injective⟩

/-! Re-enter the upper algorithm using exactly the refreshed physical cabinet and stock produced by the bounded re-entry program. -/
set_option maxHeartbeats 910000 in
theorem InPort.restage (w : InPort x τ₁ b root mask v X)
    (q : Face x root X (topForm Ω B) p P B)
    (g : Tops x (topForm Ω B) root (origins x n) p x.count X.full B P f G)
    (s : SurfaceData τ₁ x X p Ω)
    (a : Restart.Marks τ₁ u₀) (b₁ : UniformGate τ₁ x.rows)
    (enc : Flip.Encodes x.table.1 (topForm Ω B) (rowBits n x.rows))
    (un : X.uniform (tones n x.rows)) (last : X.Lasting root (tones n x.rows))
    (times : ∀ i ∈ X.hidden, len i.val = len (root i).val)
    (bound : ∀ i ∈ X.hidden, 0 < len i.val)
    (hi : (chosen r a₁.2).Nonempty) (lim : 5*x.rows ≤ opt.1^12) (d D t : ℕ) :
    let z₀ := incoming x v b u₀ m d D t mask len
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V)
      (D₀ : Family F (Fin n) U) (R : Hubs D₀ V) (pieces : V → FamilyOut F (Fin n)),
      Restaged (a₁:=a₁) τ₁ z₀.restored z₀.stock b (completed root τ₁) x.table opt Ω P R pieces := by
  have y := w.dormant q
  have j := w.launch q
  have h := j.marking (y.face q b.2.1) y.stable
    (fun i m => by rw [y.same (X.hidden_subset m),times i m]) bound
  obtain ⟨f₁,G₁,z⟩ := (w.landing q s).full (y.tops q w.count w.current w.entries g)
  intro z₀
  refine ⟨Tips f₁,Main f₁,inferInstance,inferInstance,_,z.hubs,outputs f₁ G₁,?_⟩
  unfold Reentry.restored Reentry.depot Reentry.stock Reentry.mapped Reentry.file
  rw [show z₀.width = n from w.size]
  exact z.restaged j a b₁ h rfl rfl y.stable enc un last (fun _ d => y.same d) hi lim

end Bound

end NR53.Branched.Rescan.Period
