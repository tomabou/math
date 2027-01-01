import FastLDMI.Global.Sprint.Track

/-! # Returning the reoriented forest to the ordinary representation -/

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

theorem corner (X : Matrix V V K) (M : Polar.Change V K) :
    zBlock (slide X * M) = zBlock M := by
  ext i j
  simp [zBlock,slide,Matrix.mul_apply,Fintype.sum_sum_type,one_apply]

theorem restore (v : Mirror (Tier.plain Q) .empty x y H)
    (t : Arbor.Forest Q All x X) (h : Alt Q.mat) :
    Arbor.Forest Q All y (H * X) := by
  obtain ⟨M,b,e⟩ := Tier.enter t h
  have m := v.cache (closed_all _) b
  have w : slide y.B * (Polar.basis H * M) = screen (H*X) Q.mat := by
    rw [v.total,e,screen,←Matrix.mul_assoc,basis_mul]
    rfl
  have a : zBlock (Polar.basis H * M) = H*X := by
    rw [←corner y.B,w]
    exact (screen_projects _ _).block
  have r : Readout All y.toBed (Polar.basis H * M) Q.mat :=
    Readout.all (by rw [a];exact w)
  have k := m.restore (fun _ _ => rfl) r h
  rw [a] at k
  exact k

theorem placed {E : Type} {g : V → E} {f : E → E → ℤ}
    (v : Mirror (Tier.plain Q) .empty x y H) (b : Placed g f x.toBed) :
    Placed g f y.toBed := by
  have same {i j} (e : x.m i = x.m j) : g i = g j := by rw [← b.fixed i,e,b.fixed]
  refine ⟨fun i => same ((v.labels _ _).mpr (v.fixed i)),?_⟩
  intro i j n
  obtain ⟨u,w,r,t,z,p,q⟩ := v.around n
  have l := b.price z
  rw [same r,same t] at l
  exact l.trans (add_le_add p q)

theorem single_price (v : Mirror (Tier.plain Q) .empty x y H)
    (t : Arbor.Forest Q All x X) (i : V) (h : Q.mate i = i) : y.q i = x.q i := by
  have eq : (H*H⁻¹) i i ≠ 0 := by rw [mul_nonsing_inv _ v.compatible.unit];simp
  rw [mul_apply] at eq
  obtain ⟨j,_,a⟩ := exists_ne_zero_of_sum_ne_zero eq
  have e := left_ne_zero_of_mul a
  have r := right_ne_zero_of_mul a
  have p := v.compatible.filt e
  have b := v.compatible.inv.filt r
  have k : j = i := t.isolated trivial h trivial (v.aligned.inverse r)
  rw [k] at p b
  exact le_antisymm p b

end
end FastLDMI.Global.Sprint
