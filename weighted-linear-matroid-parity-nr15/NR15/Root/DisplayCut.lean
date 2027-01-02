import NR15.Root.DisplayRetireSpan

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
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {s : Stack}

local notation "past" => retire B s t

structure Cut (H V J : Finset ℕ) (r : ℕ → ℕ) (s : Stack) : Prop where
  sub : J ⊆ H
  tally : support s = plus r H \ plus r J
  tail : ∀ i ∈ plus r J, ∀ j ∈ support s, i < j
  transit : support s ⊆ plus r (V ∩ H)

variable (v : Layout B Y t b)
  (u : Snapshot ι χ m z e H V r B Y (Gate.extent B) t)
  (c : Cut H V J r s)
include v u c

theorem Layout.pop : Span B Y z (past) Y z t m := by
  refine v.span ?_
  intro i d
  rw [c.tally] at d
  exact (Gate.existsAt_iff.mp ((u.focus _).mpr (mem_sdiff.mp d).1)).2.2

theorem Layout.drop_window : Window (past) J (V ∩ J) r := by
  have h := (v.pop u c).window u.window ((Pipe.mono u.panel.sub).trans u.panel.active) v.short
  have m : plus r H ⊆ plus r J ∪ support s := by
    rw [c.tally]
    intro i d
    by_cases a : i ∈ plus r J
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_sdiff.mpr ⟨d,a⟩)
  constructor
  · intro i d
    rcases mem_union.mp (m (h.unit d)) with a|a
    · exact a
    exact ((mem_sdiff.mp d).2 (u.panel.pure (c.transit a))).elim
  intro j d i g
  rcases mem_union.mp
    (m (h.path j (Pipe.mono (inter_subset_inter (Subset.refl _) c.sub) d) i g)) with a|a
  · exact a
  exact ((c.tail _ (Pipe.mono inter_subset_right d) _ a).not_ge (Gate.gate_iff.mp g).2.1.le).elim

theorem Layout.drop (p : t+1 < b) :
    Snapshot ι χ m z e J V r (past) Y (Gate.extent B) (t+1) := by
  have g := (v.pop u c).toPreserves.sub
    ((Pipe.mono c.sub).trans u.panel.active)
  have y := (u.panel.restrict c.sub).transfer g
  rw [inter_assoc,inter_eq_right.mpr c.sub] at y
  refine ⟨y,(u.label.restrict c.sub).transfer g (fun _ _ => rfl),
    ?_,v.drop_window u c,fun _ d => u.size _ (Pipe.mono c.sub d),le_rfl,v.short⟩
  have q := v.retire_focus (s:=s) p u.focus
  have r₀ : plus r H \ support s = plus r J := by
    rw [c.tally]; ext i; simp only [mem_sdiff]
    exact ⟨fun h => by_contra fun z => h.2 ⟨h.1,z⟩,fun h => ⟨Pipe.mono c.sub h,fun z => z.2 h⟩⟩
  rwa [r₀] at q

end NR15.Root.Display
