import FastLDMI.Global.Split
import FastLDMI.Window.Patch.Levels
import FastLDMI.Window.Reopen

/-! # Measuring the depth requiring renormalization after each unit -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Sprint
open Numeric Distance Arbor Tier Polar Gliding Gliding.Canopy
noncomputable section
variable {T W I V K : Type} [Field K] [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq W] [DecidableEq I] [DecidableEq V]
  {B : Numeric.Tree T W} {P : Finset W} {S : Chart T I K}
  {U U' : Store (Axes T I) K} {D : MatrixD (Axes T I) W}
  {A G L : Square T I K} {x y : Store V K} {p : Motion.Decision V K}
  {m N n d j : ℕ} {k : ℤ} {R : V → Prop}
  {X Y H C : Matrix V V K} {M : Polar.Change V K} {Q : Arbor.Input V K}
  {a : Axis W} {v : Axis V} {ε γ : ℝ} {β : MM.Bank}

open Gliding.Conform

def Loose (n d : ℕ) (x : Store V K) :=
  ∀ i, Before n .empty (· ∈ (univ : Finset V)) x i d

theorem initial (p : Tier.Normal n .empty All x) : Loose n 0 x :=
  fun i => incoming p _ i _

theorem reverse {t u : Twig V K} (a : Patch.Copy R t u) : Patch.Copy R u t := by
  cases a with
  | same => exact .same _
  | pair f => exact .pair (fun i j p q => (f _ _ p q).symm)
  | fork f g => exact .fork (fun i p => (f _ p).symm) (fun i j p q => (g _ _ p q).symm)

theorem patchback {B₁ : Book V K} {Y₀ : Bin V K}
    (w : Tier.Move B₁ Y₀ x M p k k) (i : V) :
    let z := stage B₁.mate x p k
    let y := release z
    Patch.Copy (clan y.m i)
      ((Patch.move B₁.mate x p k).nodes (y.m i))
      (y.nodes (y.m i)) := by
  let z := stage B₁.mate x p k
  let g := Patch.compose B₁.mate x p k
  change Patch.Copy (clan (release z).m i)
    (recover g (scatter z i)) (recover z (scatter z i))
  rw [recover,recover,show below g (scatter z i) = below z (scatter z i) from Patch.packet_eq w _,
    below_eq (w.pending.same i)]
  cases t : below z i with
  | some v => exact .same _
  | none =>
    obtain ⟨a,c,_⟩ := Patch.live w.pending t
    change scatter z i = z.m i at a
    rw [a,c]
    exact reverse (Patch.copy w (w.fixed i))

theorem next (h : Arbor.Change Q x X p 1) (l : Loose n d x) :
    Loose n (d+1) (advance Q.mate x p 1) := by
  obtain ⟨_,w,_⟩ := Gliding.ordinary h le_rfl
  intro i
  have t := (Patch.level w l (fun j r => (r (mem_univ _)).elim) i).loose
  rw [Patch.same_m w] at t
  exact ⟨(patchback w i).slack t,fun q => (q (mem_univ _)).elim⟩

end
end FastLDMI.Global.Sprint
