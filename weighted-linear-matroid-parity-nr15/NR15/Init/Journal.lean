import NR15.Init.Quota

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
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
local notation "sys₀" => net sens core d slack u B K ρ


def depth (r : Reply F) := r.2.2.1
def Safe (chan : Channel F Z) := ∀ y₀ l y₁ k, chan y₀ l y₁ k →
  depth y₁.2.2 ≤ depth y₀.2.2 + l.length + k

theorem play_bound {p : Act X (Msg F)} {a b : X} {ys : List (Msg F)}
    (e : Play p real a l ys b k) : ys.length ≤ l.length + k := by
  induction e with
  | done => simp
  | spin _ _ h | next _ _ h =>
    unfold keep;split <;> (try simp only [List.length_cons]) <;> omega

theorem Safe.stage (v : Safe chan) (st : Act X (Msg F)) : Safe (WP.stage chan st) := by
  rintro a l b k ⟨ys,i,j,f,h,rfl⟩
  have m : depth b.2.2 ≤ depth a.2.2 + ys.length + j := v _ _ _ _ h
  have n := play_bound f
  omega

theorem Safe.page (v : Safe chan) (J : Zone D X) (driver : Driver P)
    (loader : Bool → ℕ → Vector F) (clk : Mode) :
    Safe (Batch.channel J driver loader clk chan) :=
  fun _ _ _ _ h => ((v.stage (pageStep F)).stage (markStep loader)) _ _ _ _ h

theorem Safe.wrap (v : Safe chan) (sens : Sensor F X) (core : Kernel F P)
    (driver : Driver P) (J : Zone D X) (B : ℕ) :
    Safe (wrap sens core driver J B chan) := by
  unfold Wire.wrap Pass.above Stage
  apply Safe.stage
  unfold feed
  apply Safe.page
  unfold Pass.beneath Stage
  apply Safe.stage
  unfold Batch.stack
  exact (v.page _ _ _ _).page _ _ _ _

theorem step_bound {a b : Source.State F} {x : Option (Msg F)}
    (h : Source.act F conf B a x m b i) :
    depth b.2.2 ≤ depth a.2.2 + 1 := by
  obtain ⟨_,z,e,_⟩ := h
  have u := congrArg (fun d : Source.Output F => depth d.1.1.2.2) e.symm
  refine le_trans u.le ?_
  change depth (Source.update _).1.1.2.2 ≤ _
  unfold Source.update Source.respond Source.monitor Source.altered
  dsimp only
  split_ifs <;> first | exact le_refl _ | exact Nat.le_succ _ |
    (change depth a.2.2 - 1 ≤ depth a.2.2 + 1; omega)

theorem source_play {a b : Source.State F} {ys : List (Msg F)}
    (h : Play (Source.act F conf B) real a l ys b i) :
    depth b.2.2 ≤ depth a.2.2 + l.length + i := by
  induction h with
  | done => simp
  | spin e _ t | next e _ t =>
    have w := step_bound e
    try simp only [List.length_cons]
    omega

theorem sink_safe (conf : Source.Params) (B : ℕ) : Safe (transducer F conf B) :=
  fun _ _ _ _ h => source_play h

end Wire
end NR15.WP
