import NR15.Init.Initial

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
variable {w : Stock M marks tips} {e : Installed J sens tips}


theorem first_dir (J : Zone D X) (b : Book R V A sens) (p : Atlas R V A)
    (l : Log F) (h : b.count = M.tickets) :
    Directory J b l p (Back.emptyIndex F) := by
  refine ⟨⟨WP.Union.new ?_ ?_,?_⟩,fun i v => False.elim (Bool.false_ne_true v)⟩
  · rw [h,J.height]; exact M.ordered.trans_lt M.heap
  · exact fun _ h => h
  intro i _ j _ e₀
  change Heap.label _ ((fun _ => 0),Forest.zero) _ = Heap.label _ ((fun _ => 0),Forest.zero) _ at e₀
  rw [WP.Union.beginning] at e₀
  change i = j at e₀
  rw [e₀]

structure Ready (box : Station D Z Y) (p : Atlas R V A) (y : Y) : Prop where
  ok : box.Ok p y
  log : box.log y = Log.none F
  safe : ∀ q T, box.Safe q T y

theorem ready0 (D : Level M) (p : Atlas R V A) : Ready (origin D) p (Log.none F) :=
  ⟨⟨fun _ h => False.elim (notMem_empty _ h),trivial⟩,rfl,
    fun _ _ => ⟨fun _ h => False.elim (notMem_empty _ h),trivial⟩⟩

variable {y : Y}
def setup (w : Stock M marks tips) (e : Installed J sens tips) (y : Y) :=
  build (M:=M) (book w e) (init J.cfg marks) (Back.emptyIndex F) y

theorem Ready.more (r : Ready box p y) (w : Stock M marks tips)
    (e : Installed J sens tips) (v : Original M p) :
    Ready (layer J sens box) p (setup w e y) :=
  ⟨⟨fun _ h => False.elim (notMem_empty _ h),first_board w e,first_sync w e v,
    first_dir J _ p _ rfl,r.ok,fun i _ _ _ => v.slot _ i⟩,rfl,
    fun q T => ⟨fun _ h => False.elim (notMem_empty _ h),r.safe q T⟩⟩

end Wire
end NR15.WP
