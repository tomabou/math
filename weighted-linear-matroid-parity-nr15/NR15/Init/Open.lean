import NR15.Init.Stock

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


def listed (J : Zone D X) := V.filter (· < J.top.cut)
theorem listed_iff : i ∈ listed J ↔ i ∈ V ∧ i < J.top.cut := mem_filter

def book (w : Stock M marks tips) (e : Installed J sens tips) : Book R V A sens where
  dag := M.dag
  old := M.old
  heads := M.heads
  hue := M.hue
  color := M.ink
  env := J.cfg.2.1
  file := J.cfg.files
  count := M.tickets
  domain := listed J
  val := A
  window := by
    change Window R V M.hue J.cfg.low J.cfg.high J.cfg.tile
    rw [J.low,J.high];exact e.pane
  tiles := by
    intro i h v
    exact listed_iff.mpr ⟨h,J.high ▸ (show i < J.cfg.high from v)⟩
  bound := fun _ h => M.small _ (listed_iff.mp h).1
  code := fun _ h => by rw [e.code (M.small _ (listed_iff.mp h).1)];rfl
  genuine := by
    intro i h _
    obtain ⟨a,b⟩ := listed_iff.mp h
    rw [e.code (M.small _ a),ite_eq_left b]
    exact ⟨a,rfl,rfl,rfl⟩
  visible := by
    intro i h v
    change J.cfg.high ≤ _ at v
    rw [J.high] at v;exact False.elim ((listed_iff.mp h).2.not_ge v)
  live := fun i h => M.dag.live i (listed_iff.mp h).1
  mono := fun i h => by
    have y := (listed_iff.mp h).1
    rw [e.code (M.small _ y)]
    exact M.mono i y
  below := by
    intro i h
    change Short R (A i) J.cfg.high
    rw [J.high]
    exact (short_old M.dag (listed_iff.mp h).1).up (listed_iff.mp h).2.le
  ending := by
    intro i h u₀
    obtain ⟨a,b⟩ := listed_iff.mp h
    change J.cfg.high > i → _ at u₀
    rw [J.high] at u₀
    change EndAt (pane R J.cfg.low J.cfg.high) _ _
    rw [J.low,J.high,e.code (M.small _ a)]
    exact ending (w.endAt i a (u₀ b)) ((short_old M.dag a).up b.le)
  sense := by
    intro i h _
    change ShowAt (pane R J.cfg.low J.cfg.high) _ _
    rw [J.low,J.high]
    exact e.senses (listed_iff.mp h).1 (listed_iff.mp h).2

theorem mat (w : Stock M marks tips) (e : Installed J sens tips) :
    Match J (book w e) := by
  refine ⟨⟨rfl,fun _ _ _ => rfl,e.seen⟩,⟨?_⟩,?_,rfl,rfl,?_,rfl,rfl⟩
  · intro i h l
    change J.cfg.high ≤ _ at l
    rw [J.high] at l
    exact False.elim ((listed_iff.mp h).2.not_ge l)
  · funext i
    change kind (J.cfg.files i).1 = _
    rcases lt_or_ge i M.tickets with v|v
    · rw [e.code v];rfl
    rw [e.data,startFile,tab_out _ _ v,w.colors i v];rfl
  · intro i h
    obtain ⟨a,b⟩ := listed_iff.mp h
    change name (J.cfg.files i).1 = _
    rw [e.code (M.small _ a),ite_eq_left b,Level.real b];rfl

theorem tag (h : i ∈ (book w e).domain) : (book w e).tag i = i := by
  rw [(mat w e).tag _ h,Level.real (listed_iff.mp h).2]

end Wire
end NR15.WP
