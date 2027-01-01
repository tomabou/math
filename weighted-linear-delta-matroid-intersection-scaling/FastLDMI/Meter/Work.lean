import FastLDMI.Meter.Funding

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Meter
open Arbor Polar Motion Isle Stability
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open Hunt.Code
variable {n B : ℕ}

def work (n B : ℕ) (C : Finset V) (x y : Store V K) (u : ℤ) : ℤ :=
  ((n:ℤ)+1)*u + 2*credit n B C x y u + pairs x.m C - pairs y.m C

theorem work_zero (n B : ℕ) (C : Finset V) (x : Store V K) : work n B C x x 0 = 0 := by
  simp [work,credit_refl]

theorem work_add (n B : ℕ) (C : Finset V) (x y w : Store V K) (u l : ℤ) :
    work n B C x w (u+l) = work n B C x y u + work n B C y w l := by
  rw [work,credit_add n B C x y w,work,work]
  ring

theorem work_unit (n B : ℕ) (z : Shift C x y 1) :
    (n:ℤ)+1+pairs x.m C+pairs y.m C ≤ work n B C x y 1 := by
  unfold work
  have := credit_pairs n B (show (0:ℤ)<1 by decide) z
  omega

theorem work_bound (n B : ℕ) (C : Finset V) (x y : Store V K) (u : ℤ) :
    work n B C x y u ≤
      ((n:ℤ)+1)*u + 2*credit n B C x y u + pairs x.m C := by
  unfold work; omega

open Grove Grove.Code
theorem charged [DecidableEq K] (z : Scene P C x L) (g : Beam C x.q p f)
    (v : Axis V) (h : V) (B : ℕ) :
    let t := Grove.Code.run v C h P.mate x p f
    Done P C x L p f t.val ∧ Shift C x t.val.store 1 ∧
      (t.time:ℤ) ≤ 82000*work v.len B C x t.val.store 1 := by
  intro t
  have ⟨r,w⟩ := Grove.Code.update z g v h
  have a : Shift C x t.val.store 1 := by
    change Shift C x (Grove.Code.run v C h P.mate x p f).val.store 1
    rw [r.eqn]
    exact (shift_clean z r.found).mono (subset_univ _)
  refine ⟨r,a,?_⟩
  have b := work_unit v.len B a
  change t.time ≤ 82000*(v.len+1+pairs x.m C+pairs t.val.store.m C) at w
  omega


end
end FastLDMI.Meter
