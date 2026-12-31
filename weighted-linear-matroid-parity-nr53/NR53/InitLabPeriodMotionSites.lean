import NR53.InitLabPeriodMotionDepth
import NR53.InitLabPeriodStaged
import NR53.WideLabUpperSite

/-! Rebuild the casting with the exact durations read from the current stacks. The proof of the displayed upper tree uses this choice explicitly. -/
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
variable {rank : ℕ} {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' V'}
  {pieces' : V' → FamilyOut F (Fin n)}

theorem Live.timed
    (v : Live (a₁:=a₁) τ₁ y c b root Y₁ opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀) :
    ∃ shape, Casts (Mark.mixed m b (Bottom.names y) root shape
      (fun i => currentLengths n y i.val)) c
      (Mark.color (layout τ₁) root {i | c.virtual i.val = true} (leafPrice n (c.strip y)))
      (leafPrice n (c.strip y)) (Front.paint n y.1.1) := by
  obtain ⟨sh,sp,k⟩ := v.stage.image.casting
  exact ⟨sh,k.real,k.realAtom,k.pair,k.marks,k.cutAtom,
    fun i h => ⟨(k.cutShape i h).1,(v.lengths i h).2⟩,k.cutSide⟩

/-! A cut site is exactly its fixed owner's class. Every member reads the same positive duration from the live cabinet. -/
structure Durations (c : Stock F) (y : Cabinet F) (root : Fin n → Fin n)
    (X : Upper (Fin n)) : Prop where
  hidden : ∀ i, c.virtual i.val = true ↔ i ∈ X.hidden
  exactSite : ∀ l β, X.Site l β → ∃ j ∈ β.zone, root j = j ∧
    (∀ i, i ∈ β.zone ↔ root i = j) ∧ ∀ i ∈ β.zone, (currentLengths n y i.val:ℤ) = l

theorem named_site {w : Casting n m}
    (q : MapsCuts w X) (h : Refill.Labels w.root w.root X) (e : X.Site l β) :
    ∃ j ∈ β.zone, w.root j = j ∧ (∀ i, i ∈ β.zone ↔ w.root i = j) ∧
      (w.duration j:ℤ) = l := by
  induction X with
  | real => exact False.elim e
  | cut =>
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨j,z,b,_,t⟩ := q
    exact ⟨j,z,b,fun i => ((h j z).2 i).trans (by rw [b]),t⟩
  | merge _ _ u v =>
    rcases e with m|m
    · exact u q.1 h.1 m
    exact v q.2 h.2 m
  | rise _ _ u => exact u q h e

theorem hidden_has_site (h : i ∈ X.hidden) : ∃ l β, X.Site l β ∧ i ∈ β.zone := by
  induction X with
  | real => exact False.elim h
  | cut m β => exact ⟨m,β,⟨rfl,rfl⟩,h⟩
  | merge _ _ u v =>
    rcases h with m|m
    · obtain ⟨l,β,e,i⟩ := u m
      exact ⟨l,β,.inl e,i⟩
    obtain ⟨l,β,e,i⟩ := v m
    exact ⟨l,β,.inr e,i⟩
  | rise _ _ u => exact u h

theorem Live.duration
    (v : Live (a₁:=a₁) τ₁ y c b root Y₁ opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (mk : Markers (Mark.mixed m b (Bottom.names y) root shape
      (fun i => currentLengths n y i.val)) c π s X)
    (zone : X.zone = Stock.scope R (others R g₀)) :
    Durations c y root X := by
  refine ⟨?_,?_⟩
  · intro i
    rw [mk.cuts,zone]
    exact ⟨fun h => ⟨Classical.byContradiction (fun e => v.stage.image.outside _ e h),h⟩,
      And.right⟩
  intro l β e
  obtain ⟨j,z,h,p,t⟩ := named_site mk.maps mk.labels e
  refine ⟨j,z,h,p,?_⟩
  intro i e
  exact (congrArg Nat.cast (v.common_length ((p i).mp e |>.trans h.symm))).trans t

end Bound

end NR53.Branched.Rescan.Period
