import NR53.InitLabPeriodReentry
import NR53.RestartDepot
import NR53.WideLabUpperFlat

/-! Static data for the reissued cabinet. The upper forest and visible table suffice, even when some leaves stand for virtual subtrees. -/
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

section
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Restart
variable {Ω : Form F (Fin n → F)} {i₂ : Fin n} {u₀ : Mem F} {i₀ : ↥S}
namespace Bound

structure SurfaceData (τ : Reprice.Task (Ordinary.Name m S) n) (x : Refill.File F)
    (X : Upper (Fin n)) (p : Fin n → ℤ) (Ω : Form F (Fin n → F)) : Prop where
  stored : StoredAt n x.rows x.blocks x.count Set.univ Ω
  outside : ∀ i ∉ realm τ, p i = x.table.2 i.val
  legal : Wedge.Legal p (tones n x.rows) Ω
  blank : Spin.Blank X.full Ω
  silent : IsolatedRows (Spin.physical Ω) (dummyRow τ)
  quiet : ∀ i, dummyRow τ i → p i = 0
  evenUnit : ∀ a, p (Units τ a) % 2 = 0
  light : ∀ a, (Units τ a).val < x.rows

structure Landing (τ : Reprice.Task (Ordinary.Name m S) n) (x : Refill.File F)
    (X : Upper (Fin n)) (root : Fin n → Fin n) (p : Fin n → ℤ)
    (P : FamilyOut F (Fin n)) (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (Ω : Form F (Fin n → F)) : Prop extends SurfaceData τ x X p Ω where
  size : x.width = n
  small : x.rows ≤ n
  area : X.zone = realm τ
  label : ∀ i : Fin n, x.root i.val = (root i).val
  off : ∀ i ∉ realm τ, root i = Recording.label τ i
  stays : ∀ i ∈ realm τ, root i ∈ realm τ
  face : Face x root X (topForm Ω B) p P B
  count : x.count = X.nodes

theorem InPort.landing (w : InPort x τ b root mask v X)
    (q : Face x root X (topForm Ω B) p P B) (s : SurfaceData τ x X p Ω) :
    Landing τ (refreshed n x b.2.1) X (completed root τ) p P B Ω := by
  have a₀ := w.dormant q
  refine ⟨⟨s.stored,s.outside,s.legal,s.blank,s.silent,s.quiet,s.evenUnit,s.light⟩,
    w.size,w.rows,w.realm,refresh_root w.entries w.current,?_,?_,a₀.face q b.2.1,w.count⟩
  · intro i h
    exact a₀.outside (w.realm.symm ▸ h)
  intro i h
  have r : i ∈ X.zone := w.realm.symm ▸ h
  rw [a₀.same r,← w.realm]
  exact a₀.inside r

end Bound
end

/-! The dormant gate coordinates keep their leaves and have the prescribed contact blocks. -/
section
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Restart
variable {Ω : Form F (Fin n → F)} {i₂ : Fin n} {u₀ : Mem F} {i₀ : ↥S}
namespace Bound
namespace Landing
variable (u : Landing τ x X root p P B Ω)

include u

theorem built : Upper.Build true X root (origins x n) p (tones n x.rows) P B :=
  u.face.tape.kept.taped.built

theorem outer_name (a : ↥S) (i : Fin n) :
    root i = gate τ a ↔ Recording.label τ i = gate τ a := by
  by_cases v : i ∈ realm τ
  · exact iff_of_false (fun e => gate_out _ _ (e ▸ u.stays _ v))
      (fun e => gate_out _ _ (e ▸ root_in v))
  rw [u.off _ v]

theorem external_cell (e : i ∉ realm τ) : x.cell i.val x.count = x.seed i.val := by
  have h := u.face.tape.kept.taped.span
  rw [Nat.zero_add,← u.count,u.area] at h
  exact Refill.after h (Nat.zero_le _) e

theorem external_pile (e : i ∉ realm τ) : x.pile n x.count i = blankPile F := by
  rw [Refill.File.pile,u.external_cell e]
  rfl

theorem external_price (e : i ∉ realm τ) :
    Live x n x.count i (Recording.label τ i) (p i) := by
  rw [u.outside _ e]
  constructor
  · rw [u.external_cell e]
    exact (u.label _).trans (congrArg Fin.val (u.off _ e))
  rw [Refill.File.price,u.external_cell e]
  rfl

theorem top_zero (h : dummyRow τ i) (e : i₂ ∉ realm τ) : topForm Ω B i i₂ = 0 := by
  have y : i ∉ X.zone := by rw [u.area]; exact fun z => real_active τ z h
  rw [← u.area] at e
  exact (Spin.forest_outside Ω u.built.operator u.built.confined y e).trans (u.silent i h i₂)

theorem top_blank (a : ↥S) (h : i = Units τ a ∨ i = gate τ a)
    (e : i₂ = Units τ a ∨ i₂ = gate τ a) : topForm Ω B i i₂ = 0 := by
  rcases h with rfl|rfl <;> rcases e with rfl|rfl
  · exact (Spin.forestForm Ω B).alt _
  · change (Spin.forestForm Ω B).val (axis F _) (axis F _) = _
    rw [Form.skew]
    exact (congrArg Neg.neg (u.top_zero ⟨_,rfl⟩ (unit_out τ a))).trans neg_zero
  · exact u.top_zero ⟨_,rfl⟩ (unit_out _ _)
  · exact u.top_zero ⟨_,rfl⟩ (gate_out _ _)

theorem free (e : i ∉ realm τ) (i₂ : Fin n) :
    topForm Ω B i i₂ = Spin.mat B (axis F i) ⬝ᵥ Spin.physical Ω *ᵥ Spin.mat B (axis F i₂) := by
  rw [← u.area] at e
  rw [topForm,Spin.forest_step _ u.built.operator u.built.confined.one]
  change Spin.physical (Spin.form B) i i₂ + Ω.val (Spin.mat B (axis F i)) (Spin.mat B (axis F i₂)) = _
  rw [u.built.confined.off e,zero_add]
  exact congrArg (fun X : Form F (Fin n → F) =>
    X.val (Spin.mat B (axis F i)) (Spin.mat B (axis F i₂))) (matrix_read Ω).symm

end Landing
end Bound
end

end NR53.Branched.Rescan.Period
