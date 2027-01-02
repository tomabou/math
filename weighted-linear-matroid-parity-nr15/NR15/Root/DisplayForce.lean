import NR15.Root.DisplayGate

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

variable {Y : Cards F} {s : Stack} {G : Lamps} {X₀ : Rotor F}

variable {M : Matrix I I F} {h' δ : I → I} {A₀ T₀ Z₀ : Finset I}
  {ends : Bool → I}

structure Force (K M : Matrix I I F) (h h' : I → I) (ρ : I → ℕ) (δ : I → I)
    (S U T₀ Z₀ : Finset I) (R V : Finset ℕ) (e : ℕ → Role I F) (ends : Bool → I)
    (P H : Finset ℕ) (ι : I → ℕ) (χ : I → Bool) (m : ℕ) (z : Notes F)
    (r : ℕ → ℕ) (B : Gate.Board) (Y : Cards F) (G : Lamps) (l t n : ℕ)
    (s : Stack) : Prop extends Passage K M h h' ρ δ S U T₀ Z₀ R V e ends P where
  light : Light R V (logical K e (incoming e)) H
  panel : Panel ι χ m z e H (V ∩ H) r B
  label : Labels ι χ m e H r B Y
  focus : Focus B (plus r H) t
  size : ∀ i ∈ plus r H, i < l
  limit : t < n
  picks : Stack.Lists s P
  lamps : ∀ i ∈ V, (e i).tier ≠ true → (G.1 (ι (out e i)) = true ↔ out e i ∈ T₀)
  move : ∀ i ∈ retained T₀ e P V, (e i).tier ≠ true →
    G.2.1 (ι (out e i)) = ι (h' (out e i)) ∧ G.2.2 (ι (h' (out e i))) = χ (h' (out e i))
  faithful : Set.InjOn ι T₀
  room : 1 < m

variable (w : Force K M h h' ρ δ S U T₀ Z₀ R V e ends P H ι χ m z r B Y G l t n s)
include w
local notation "motor" => rotor B Y G l t n (tags Y s)
local notation "rest" => survivors T₀ e P R V ∩ H
local notation "keepV" => retained T₀ e P V ∩ H
local notation "cur" => current h' T₀ e P

theorem Force.active : P ⊆ H := w.light.active w.dag w.best.sub w.best.ok

theorem Force.hit (d : i ∈ H) : used motor i = true ↔ ¬Free e P i :=
  touched_iff w.toFile w.label w.picks w.active w.light.sub d

theorem Force.touch (d : i ∈ H) : isOld motor i = true :=
  (w.focus _).mpr (more d)

theorem Force.tags (d : i ∈ H) :
    arm motor i = true ↔ i ∈ V ∧ (e i).tier ≠ true := by
  change decide (kind Y i = 2) = true ↔ _
  rw [decide_eq_true_eq,w.label.tag _ d]
  by_cases f : i ∈ V
  · rw [and_iff_right f]
    have h := w.valid i f
    cases u : e i with
    | source => rw [u] at h; cases h
    | first => simp [code,Role.tier]
    | second => simp [code,Role.tier]
  obtain ⟨_,_,g⟩ := w.source _ (mem_sdiff.mpr ⟨w.light.sub d,f⟩)
  simp [f,g,code]

theorem Force.identity (d : i ∈ H) (u : (e i).tier ≠ true) : r i = i :=
  by_contra fun v => u (w.panel.keys.fresh _ d v).2

theorem Force.pin (d : i ∈ H) (u : (e i).tier ≠ true) :
    Display.pin motor i = ι (out e i) := by
  change Gate.outgoing B i = _
  simpa only [w.identity d u] using w.panel.out i d

theorem Force.turn (d : i ∈ H) :
    Display.turn motor i = true ↔ i ∈ rewired T₀ e P V := by
  rw [Display.turn,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,w.hit d,w.touch d,w.tags d,
    mem_rewired,mem_retained]
  constructor
  · rintro ⟨⟨⟨_,a⟩,b,f⟩,c⟩
    change G.1 (Display.pin motor i) = true at c
    rw [w.pin d f] at c
    exact ⟨⟨b,.inr ⟨f,(w.lamps _ b f).mp c⟩⟩,a⟩
  rintro ⟨⟨b,t⟩,a⟩
  obtain ⟨f,c⟩ := t.resolve_left a
  refine ⟨⟨⟨rfl,a⟩,b,f⟩,?_⟩
  rw [w.pin d f]
  exact (w.lamps _ b f).mpr c

end NR15.Root.Display
