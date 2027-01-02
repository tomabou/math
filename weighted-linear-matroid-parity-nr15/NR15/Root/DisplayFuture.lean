import NR15.Root.DisplayFrame

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} {u : Flag.Note I F}
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

/-- The future can add newer columns and shorten lifetimes, while the
events at and before the given instant are frozen. -/
structure Future (B : Gate.Board) (Y : Cards F) (C : Gate.Board)
    (Y' : Cards F) (t : ℕ) : Prop extends Preserves B C (Gate.rows B) where
  bound : Gate.extent B ≤ Gate.extent C
  low : ∀ i ∈ Gate.rows C, i < Gate.extent B → i ∈ Gate.rows B
  past : ∀ a ≤ t, ∀ i, Gate.existsAt C i a = Gate.existsAt B i a
  data : ∀ i ∈ Gate.rows B, Y' i = Y i

theorem Future.refl (B : Gate.Board) (Y : Cards F) (t : ℕ) :
    Future B Y B Y t :=
  ⟨preserves (Subset.refl _) (Subset.refl _) rfl (fun _ _ => rfl),le_rfl,
    fun _ d _ => d,fun _ _ _ => rfl,fun _ _ => rfl⟩

variable (u₀ : Future B Y C Y' t)
include u₀

theorem Future.trans (u₁ : Future C Y' B' Y₀ n) (l : t ≤ n) : Future B Y B' Y₀ t :=
  ⟨u₀.toPreserves.trans (u₁.toPreserves.sub u₀.active),u₀.bound.trans u₁.bound,
    fun i d h => u₀.low _ (u₁.low i d (h.trans_le u₀.bound)) h,
    fun a v i => (u₁.past a (v.trans l) i).trans (u₀.past a v i),
    fun _ d => (u₁.data _ (u₀.active d)).trans (u₀.data _ d)⟩

theorem Future.focus (h : a ≤ t) (p : Focus B H a) :
    Focus C H a := by intro i; rw [u₀.past _ h]; exact p i

theorem Future.window (p : Window B H J r) (s : plus r J ⊆ Gate.rows B)
    (g : Gate.sources B ≤ Gate.extent B) : Window C H J r := by
  refine ⟨?_,?_⟩
  · intro i d
    obtain ⟨d,h⟩ := mem_sdiff.mp d
    have k : i < Gate.sources B := by
      by_contra! m
      exact h (Gate.col.mpr ⟨d,u₀.cut.symm ▸ m⟩)
    exact p.unit (mem_sdiff.mpr ⟨u₀.low _ d (k.trans_le g),
      fun q => k.not_ge (Gate.col.mp q).2⟩)
  intro j d i h
  have q := Gate.gate_iff.mp h
  have a := u₀.low i (Gate.existsAt_iff.mp q.2.2).1 (q.2.1.trans (Gate.row.mp (s d)).1)
  rw [u₀.gate j (s d) i a] at h
  exact p.path j d i h

theorem Snapshot.transfer (v : Snapshot ι χ m z e H V r B Y l a) (h : a ≤ t) :
    Snapshot ι χ m z e H V r C Y' l a := by
  have q := u₀.toPreserves.sub v.panel.active
  exact ⟨v.panel.transfer q,v.label.transfer q (fun _ d => u₀.data _ (v.panel.active d)),
    u₀.focus h v.focus,u₀.window v.window ((mono v.panel.sub).trans v.panel.active)
      (v.units.trans v.short),v.size,v.short.trans u₀.bound,u₀.cut.le.trans v.units⟩

end NR15.Root.Display
