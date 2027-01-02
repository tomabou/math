import NR15.Root.DisplayThin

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

structure Preserves (B C : Gate.Board) (R : Finset ℕ) : Prop where
  active : R ⊆ Gate.rows C
  cut : Gate.sources C = Gate.sources B
  names : ∀ i ∈ R, (C.2.2 i).1 = (B.2.2 i).1
  family : ∀ i ∈ R, Gate.family C i = Gate.family B i
  gate : ∀ i ∈ R, ∀ j ∈ R, Gate.gate C i j = Gate.gate B i j

variable (v : Panel ι χ m z e R V r B)
  (a₀ : Preserves B C (plus r R))
include v a₀

theorem Panel.transfer : Panel ι χ m z e R V r C := by
  have f (i : ℕ) (u : i ∈ plus r R) :
      Gate.incoming C i = Gate.incoming B i ∧ Gate.outgoing C i = Gate.outgoing B i ∧
      Gate.hue C i = Gate.hue B i ∧ Gate.ink C i = Gate.ink B i := by
    rw [Gate.incoming,Gate.incoming,Gate.outgoing,Gate.outgoing,Gate.hue,Gate.hue,Gate.ink,
      Gate.ink,a₀.names i u]
    simp
  have w (i : ℕ) (u : i ∈ R) := f i (more u)
  have g (i : ℕ) (u : i ∈ R) := f _ (lift u)
  have j (i : ℕ) (u : i ∈ V) := w i (v.sub u)
  have k : Keys V R e r (Gate.family C) := by
    refine ⟨v.keys.fresh,v.keys.hits,?_⟩
    intro i u l h
    rw [a₀.family _ (more (mem_inter.mp u).2),a₀.family _ (more (mem_inter.mp h).2)]
    exact v.keys.group _ u _ h
  refine ⟨v.toPlaces,a₀.active,fun _ t => by rw [a₀.cut]; exact v.transitAt _ t,
    fun _ t => (g _ t).2.1.trans (v.out _ t),fun _ t => (g _ t).2.2.1.trans (v.hue _ t),
    ?_,?_,?_,k,?_,?_,?_,?_,?_⟩
  · intro i t; rw [(w _ t).2.1,(w _ t).2.2.1]; exact v.proxy _ t
  · intro i t; rw [(j _ t).1,(j _ t).2.2.2]; exact v.input _ t
  · intro i t; rw [(g _ (v.sub t)).1,(g _ (v.sub t)).2.2.2]; exact v.echo _ t
  · intro i t l u
    have h := mono (r:=r) v.sub
    rw [a₀.family _ (h t),a₀.family _ (h u),(f _ (h t)).1,(f _ (h u)).1,
      (f _ (h t)).2.2.2,(f _ (h u)).2.2.2]
    exact v.copies i t l u
  · intro i t l u
    rw [a₀.gate _ (more (v.sub u)) _ (lift t)]
    exact v.before i t l u
  · intro i t l u
    rw [a₀.gate _ (more (v.sub u)) _ (lift t)]
    exact v.mask i t l u
  · intro i t; rw [a₀.gate _ (lift t) _ (more t)]; exact v.feed i t
  intro i t l u d k y
  rw [a₀.gate _ (more (v.sub t)) _ (lift y),a₀.gate _ (more (v.sub u)) _ (lift y)]
  exact v.gateCopy _ t _ u d _ y

end NR15.Root.Display
