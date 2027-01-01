import FastLDMI.Canopy.Main
import FastLDMI.Pulse.Matrix

/-! # Recovering the initial basis on the optional pairs

The stripe returned by extraction stores both matrices of each pair.
Here we read the basis matrix, the first component of the pair node. -/
open Matrix Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K]
    {k : ℕ}

def pairBasis (z : Twig (Axes T I) K) (i j : I ⊕ I) : Pulse K := do
  let a ← eval (K:=K) (.atom .unpack) z
  view a (fun _ => ref 0) (fun b =>
    view b (fun r => do
      let R ← fst r
      cell R (inr i) (inr j)) (fun _ => ref 0))

def samePair (d : Axis I) (a b : Axes T I) : Pulse Bool :=
  view a (fun _ => ref false) fun u =>
    view b (fun _ => ref false) (fun v => equal (d.sum d) u v)

def pairCell (d : Axis I) (x : Stripe (Axes T I) K) (i j : I ⊕ I) := do
  let m ← ref x.m
  let a ← read m (inr i)
  let b ← read m (inr j)
  let u ← samePair d a b
  test u (fun _ => do
    let v ← ref x.nodes
    let c ← read v a
    pairBasis c i j) (fun _ => ref 0)

def gauge (d : Axis I) (x : Stripe (Axes T I) K) : Pulse (Matrix (I ⊕ I) (I ⊕ I) K) :=
  Pulse.fill (d.sum d) (d.sum d) (pairCell d x)

theorem pairBasis_le (z : Twig (Axes T I) K) (i j : I ⊕ I) :
    (pairBasis z i j).time ≤ 30 := by
  cases z <;> simp [pairBasis,eval,Micro.Code.time,Micro.Atom.time,view,unpack,Sum.elim,fst]

theorem samePair_le (d : Axis I) (a b : Axes T I) : (samePair d a b).time ≤ 9 := by
  cases a <;> cases b <;> simp [samePair,view,equal]

theorem gauge_le (d : Axis I) (x : Stripe (Axes T I) K) :
    (gauge d x).time ≤ 500*(d.len+1)^2 := by
  refine (fill_time _ _ (n:=65) ?_).trans ?_
  · intro i j
    simp only [pairCell,bind_time,ref_time,ref_val,Pulse.read,test_time]
    have := samePair_le d (x.m (inr i)) (x.m (inr j))
    have := pairBasis_le (x.nodes (x.m (inr i))) i j
    split <;> omega
  rw [sum_len];ring_nf;omega

variable [Fintype T] [Fintype I] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K}

theorem gauge_val (d : Axis I) (w : Unroll.Path (plant S) U s) :
    (gauge d (w.x 0)).val = (w.L 0).submatrix inr inr := by
  ext i j
  simp only [gauge,fill_val,of_apply,pairCell,bind_val,ref_val,Pulse.read,
    test_val,Matrix.submatrix_apply]
  have same (y : Axes T I) (m : (w.x 0).m (inr i) = y)
      (z : Axes T I) : (samePair d y z).val ↔ y = z := by
    cases y with
    | inr u => cases z <;> simp [samePair,view,equal]
    | inl t =>
      exfalso
      have v := (w.valid 0).real (inr i)
      rw [m] at v
      generalize g : (w.x 0).nodes (inl t) = z at v
      cases v with
      | point a => exact Sum.inr_ne_inl ((a.singleton _).mp rfl)
      | pair a => exact a.ne rfl
      | fork => exact w.bottom (inr i) _ _ _ _ (by rw [m];exact g)
  simp only [same _ rfl]
  split
  · rename_i h
    have u := (w.valid 0).real (inr i)
    generalize e : (w.x 0).nodes ((w.x 0).m (inr i)) = z at u ⊢
    cases u with
    | point a =>
      have f := (a.singleton _).mp (group_self _ _)
      have m := f.trans (a.fixed.symm.trans (congrArg _ f.symm))
      cases i <;> simp [plant,FastLDMI.mate] at m
    | fork => exact (w.bottom _ _ _ _ _ e).elim
    | pair a => exact (a.read _ _ rfl h.symm).symm
  rename_i h
  exact ((w.valid 0).block.zero h).symm

end FastLDMI.Harvest.Code

