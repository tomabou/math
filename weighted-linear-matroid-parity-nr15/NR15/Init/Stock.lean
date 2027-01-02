import NR15.Wire.Launch
import NR15.WP.Origin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)


structure Stock (M : Model R V A) (marks tips : Mem ℕ) : Prop where
  colors : ∀ i, M.tickets ≤ i → M.ink i = false
  keys : seed marks = M.old
  gen : Origin V M.old
  classes : Classes R V A M.old
  endAt : ∀ i ∈ V, M.old i = i → EndAt R (A i) (tips i)

structure Original (M : Model R V A) (p : Atlas R V A) : Prop where
  key : p.key = M.old
  fresh : ∀ i, i ∉ V → p.Fresh i

theorem Stock.start (v : Stock M marks tips) : ∃ p, Original M p := by
  obtain ⟨p,h,w⟩ := Atlas.initial M.dag v.classes v.gen
  exact ⟨p,h,w⟩

theorem Original.slot (v : Original M p) (D : Level M) (i : ℕ) : Slot D p i := by
  intro h
  apply v.fresh
  intro t
  have a := M.small _ t
  rw [Level.extra h] at a
  exact (D.sep.trans (Nat.le_add_right ..)).not_gt a

def lastAt (lo y : ℕ) := if lo < y then y else 0

theorem ending {a : Col F} (h : EndAt R a i) (t : Short R a n) :
    EndAt (pane R j n) a (lastAt j i) := by
  unfold lastAt
  split
  next y =>
    obtain ⟨m,e⟩ := h.1 (by omega)
    exact ⟨fun _ => ⟨mem_pane.mpr ⟨m,by omega,lt_of_not_ge (fun b => e (t _ m b))⟩,e⟩,
      fun _ v => h.2 _ (mem_pane.mp v).1⟩
  next y =>
    refine ⟨fun a => False.elim (by omega),fun k v _ => h.2 _ (mem_pane.mp v).1 ?_⟩
    exact (le_of_not_gt y).trans (mem_pane.mp v).2.1

def startFile (F : Type) [Field F] (n lo hi : ℕ) (ink : Mem Bool) (tips : Mem ℕ) :=
  tab (emptyHead F,0) n (fun i =>
    (((i,if i < hi then i else 0),ink i,empty F),lastAt lo (tips i)))

structure Installed (J : Zone D X) (sens : Sensor F X) (tips : Mem ℕ) : Prop where
  data : J.cfg.files = startFile F M.tickets D.cut J.top.cut M.ink tips
  seen : Seen R M.hue J.cfg.total
  pane : Window R V M.hue D.cut J.top.cut J.cfg.tile
  values : ∀ i ∈ J.block, ∀ k ∈ J.block, k < i → sens.value J.cfg.board i k = A i k

namespace Installed
variable (e : Installed J sens tips)
include e

theorem code (h : i < M.tickets) :
    J.cfg.files i = (((i,if i < J.top.cut then i else 0),M.ink i,empty F),lastAt D.cut (tips i)) := by
  rw [e.data,startFile,tab_in _ _ h]

theorem senses (w : i ∈ V) (h : i < J.top.cut) :
    ShowAt J.block (readAt (sens.value J.cfg.board) (direct F i)) (A i) := by
  intro j v
  rw [← read_direct M.dag w (mem_pane.mp v).1]
  by_cases t : j < i
  · have y : i ∈ J.block := mem_pane.mpr ⟨M.dag.sub w,(mem_pane.mp v).2.1.trans t.le,h⟩
    simp only [readAt,direct,ite_eq_left t,ite_true,e.values _ y _ v t]
  simp only [readAt,direct,ite_eq_right t]
end Installed

end Wire
end NR15.WP
