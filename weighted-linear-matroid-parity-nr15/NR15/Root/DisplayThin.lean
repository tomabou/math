import NR15.Root.DisplayScene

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

variable (v : Panel ι χ m z e R V r B)
include v

theorem Panel.restrict (u : H ⊆ R) : Panel ι χ m z e H (V ∩ H) r B := by
  have a := v.narrow u
  rw [inter_comm H V] at a
  have k : Keys (V ∩ H) H e r (Gate.family B) := by
    refine ⟨fun i p h => ⟨mem_inter.mpr ⟨(v.keys.fresh _ (u p) h).1,p⟩,
      (v.keys.fresh _ (u p) h).2⟩,?_,?_⟩
    · intro i p j t n h
      obtain ⟨m,g⟩ := v.keys.hits _ (u p) _ (u t) n h
      exact ⟨mem_inter.mpr ⟨m,p⟩,g⟩
    exact fun _ p _ t => v.keys.group _ (inter_subset_inter inter_subset_left u p)
      _ (inter_subset_inter inter_subset_left u t)
  refine ⟨a,(mono u).trans v.active,fun i p => (v.transitAt _ (u p)).trans
    (mem_inter.trans (and_iff_left p)).symm,fun _ p => v.out _ (u p),
    fun _ p => v.hue _ (u p),fun _ p => v.proxy _ (u p),fun _ d => v.input _ (mem_inter.mp d).1,
    fun _ d => v.echo _ (mem_inter.mp d).1,k,?_,
    fun _ p _ q => v.before _ (u p) _ (mem_inter.mp q).1,
    fun _ p _ q => v.mask _ (u p) _ (mem_inter.mp q).1,
    fun _ p => v.feed _ (u p),
    fun _ p _ q d _ z => v.gateCopy _ (mem_inter.mp p).1 _ (mem_inter.mp q).1 d _ (u z)⟩
  intro i p j q n f
  have y : V ∩ H ⊆ R := inter_subset_right.trans u
  have z : plus r (V ∩ H) ⊆ plus r V := mono inter_subset_left
  obtain ⟨a,b,c⟩ := v.copies i (z p) j (z q) n f
  exact ⟨(v.real y (v.sub a)).mp p,(v.real y (v.sub b)).mp q,c⟩

theorem Panel.register (g : ∀ a A, Held z.1.2 z.1.1 a A → Held z'.1.2 z'.1.1 a A)
    (h : ∀ i ∈ R, r i ≠ i → Spare z'.1.2 z'.1.1 (m+r i)) :
    Panel ι χ m z' e R V r B :=
  ⟨v.toPlaces,v.active,v.transitAt,v.out,v.hue,v.proxy,fun _ t => (v.input _ t).keep g,
    fun _ t d => ⟨(v.echo _ t d).1,(v.echo _ t d).2.1,h _ (v.sub t) d⟩,
    v.keys,v.copies,v.before,v.mask,v.feed,v.gateCopy⟩

theorem Panel.exactKeys : Keys V R e r (Gate.family B) := v.keys

end NR15.Root.Display
