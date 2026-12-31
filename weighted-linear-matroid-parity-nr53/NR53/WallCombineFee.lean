import NR53.WallCombine

/-! The two sweeps run over four explicitly listed coordinates and test one scalar at a time. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a

variable {H C D : Static.Wall n r N} {i j l : ℕ}
    {p q : Node n r N × Node n r N} {stock : Depot F}
local notation "δ₀" => UMP.Frozen.Chart.positivePart (Config.frozen (Reverse.setup s Z N) t a)
local notation "δ₁" => keptPairs s Z t a
local notation "sub₀" => cuts s Z t a
local notation "tr₀" => ds.map Step2.pivot

namespace Mixture

variable {b : X → Mixture F} {x : X → Address}

theorem fixed_spot (h : Fixed F b) (q : Fixed F x) : Fixed F (fun i => (b i).spot (x i)) := by
  let f := fun i y => if serial y = serial (x i) then (1:F) else 0
  have c : ∀ g : X → Address, Fixed F g → Fixed F (fun i => f i (g i)) :=
    fun _ u => (((fixed_serial u).eq (fixed_serial q)).branch (.lit 1) (.lit 0)).congr
      (fun _ => by simp [f])
  exact (h.fst.fst.mul (fixed_sample h.fst.snd c)).add
    (h.snd.fst.mul (fixed_sample h.snd.snd c))

theorem fixed_choose {p : X → Address → Bool} (h : Fixed F b)
    (u : ∀ g : X → Address, Fixed F g → Fixed F (fun i => p i (g i))) :
    Fixed F (fun i => (b i).choose (p i) (b i).options) := by
  have step {g : X → Address} {l : X → List Address}
      (c : Fixed F g) (m : Fixed F (fun i => (b i).choose (p i) (l i))) :
      Fixed F (fun i => (b i).choose (p i) (g i::l i)) := by
    let a := fixed_spot h c
    simp only [choose]
    exact ((u _ c).both a.isZero.neg).branch (c.pair a) m
  simp only [options]
  apply step h.fst.snd.fst.fst
  apply step h.fst.snd.snd.fst
  apply step h.snd.snd.fst.fst
  apply step h.snd.snd.snd.fst
  exact ((Fixed.bit false).pair (.num 0)).pair (.lit 0)

theorem fixed_combine (h : Fixed F b) : Fixed F (fun i => (b i).combine) := by
  have u : Fixed F (fun i => (b i).first) :=
    fixed_choose (p := fun _ _ => true) h (fun _ _ => .bit true)
  exact u.pair (fixed_choose (p := fun i j => !decide (serial j = serial (b i).first.1)) h
    (fun _ t => ((fixed_serial t).eq (fixed_serial u.fst)).neg))

end Mixture

end NR53.Ladder.Wall
