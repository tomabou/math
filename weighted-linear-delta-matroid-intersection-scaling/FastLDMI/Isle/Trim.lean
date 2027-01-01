import FastLDMI.Isle.Pass
import FastLDMI.Prune.Run
import FastLDMI.Unroll.Height

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Isle
open Arbor Polar Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K}

open Prune Stability
variable {H : Finset V}

theorem clipped (z : Scene P C x L) (b : Beam C x.q p f) (H : Finset V) :
    Pass P C x L p f 0 (Prune.trim H x) ((shear H x).forward * L) (f ᵥ* (shear H x).back) := by
  have w := coherent z.forest H
  have r := allowed H x
  have v : Scene P C (Prune.trim H x) ((shear H x).forward * L) :=
    ⟨Prune.forest z.forest (alt z.skew C) H,z.ordinary,z.skew⟩
  have e : Borderless (inside C) (shear H x).back := fun _ _ n => z.link (w.localBack n)
  refine ⟨v,?_,stationary w r (fun _ _ h => z.link h) z.border z.forest.whole.2.1 _⟩
  rw [add_zero]; exact b.move e r

theorem height_trim (H : Finset V) (x : Store V K) (i : V) :
    (Prune.trim H x).heightAt i = x.heightAt i := by
  change (record H x (x.m i)).altitude i = _
  rw [record,Store.heightAt]; split
  · cases x.nodes (x.m i) <;> rfl
  · rfl

theorem joint_trim (H : Finset V) (x : Store V K) (i j : V) :
    joint (Prune.trim H x) i j = joint x i j := by
  simp only [joint,Prune.trim,record]
  split
  · split
    · cases x.nodes (x.m i) <;> rfl
    · rfl
  · rfl

def single (C H : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) :=
  Prune.trim H (advance (pad C m) x d 1)

def changeRow (C H : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) (f : V → K) :=
  releaseRow (pad C m) x d f ᵥ* (shear H (advance (pad C m) x d 1)).back

def changeBasis (C H : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) (L : Matrix V V K) :=
  (shear H (advance (pad C m) x d 1)).forward * basisAfter (pad C m) x d 1 L

theorem single_pass (z : Scene P C x L) (b : Beam C x.q p f)
    (a : Hunt.Action x.m x.B x.q p f C d) (H : Finset V) :
    Pass P C x L p f 1 (single C H P.mate x d) (changeBasis C H P.mate x d L)
      (changeRow C H P.mate x d f) := by
  have k := unit z b a
  have m := k.compose (clipped k.scene k.beam H)
  rw [add_zero] at m
  exact m


end
end FastLDMI.Isle
