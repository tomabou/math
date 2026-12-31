import Rank2.PivotLocal.Advance
import Rank2.PivotLocal.ThinOut

/-! Select rows and columns after a successful response by scanning the footprint and compressing two tall panels. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {m n p d s N w H G v t r b h k : ℕ}
  {I J A B E F K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
  [DecidableEq E] [DecidableEq F] {g : Gauge K}
  {D : Instance m I J K} {W : Finset (Line m)} {Y : Finset I} {Z : Finset J}
  {x y : Fin m → K} {v₀ : Data n p m K} {z : Fin d → K}
  {u : Kernel N s w H G} {V : Wire} {ξ : V K}
  {H' : ℕ}

open Flow Large.Batch.Tuning

structure Rig (s n w H G H' : ℕ) where
  pos : 1 ≤ s
  broad : s+s ≤ n
  engine : Kernel (s*s) s w H G
  panels : Scheme n (s^3) H' G

namespace Rig
variable (c : Rig s n w H G H')

def panelPeak (s n H G H' b : ℕ) :=
  roof (s*s) H G b 2 + roof n H' G b 2

include c in
theorem allowance : s*(s^3*23 + 3*s^3) ≤ 6*w := by
  have ha := c.engine.area
  rw [show s*(s^3*23 + 3*s^3) = 26*((s*s)*(s*s)) by ring]
  omega

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem footprint_ok (D : Instance m I J K) (x : Fin m → K) (g : Gauge K) :
    Holds ((Flow.collectAll (W := Input m I J) (fun i : Line m =>
      Tests.neg (.isZero (.atIdx .snd i.1)))).map List.toFinset) (height g)
      (D.data,x) (D.data,x) (footprint x) (m*2*7) 0 := by
  have hp : Meets ((Code.snd : Code (Input m I J) _).run (height g) (D.data,x)) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hh := Flow.collectAll_spec (S := footprint x) (fun i =>
    (Tests.zero (atIdx_meets i.1 hp)).not.iff (by simp [footprint]))
  have hv := hh.map List.toFinset
  rw [orderedPart_finset,line_size] at hv
  exact hv

variable [Online.Address I] [Online.Address J] [Online.Numbered I] [Online.Numbered J]

def rows (W : Finset (Line m)) (J : Type) (hi : Fintype.card I ≤ s*s) :
    Flow (Input m I J) (Input m I J) (Finset I) :=
  (ThinOut.all c.panels s hi (E := W)).withData
    ((Kernel.cols W (left m I J)).seq Code.tr) (fun _ => .fst)

def cols (W : Finset (Line m)) (I : Type) (hj : Fintype.card J ≤ s*s) :
    Flow (Input m I J) (Input m I J) (Finset J) :=
  (ThinOut.all c.panels s hj (E := W)).withData
    (Kernel.rows W (right m I J)) (fun _ => .fst)

omit [DecidableEq J] [Fintype J] [Online.Address J] [Online.Numbered J] in
theorem rows_ok (hd : D.Small g b) (x : Fin m → K)
    (hi : Fintype.card I ≤ s*s) (hw : Fintype.card W ≤ s) :
    ∃ Y : Finset I, Fintype.card Y ≤ s ∧ space (pick D.L W)ᵀ Y = (pick D.L W)ᵀ.mulVecLin.range ∧
      Holds (c.rows W J hi) (height g) (D.data,x) (D.data,x) Y
        (8*w) (panelPeak s n H G H' b) := by
  let ξ : Input m I J K := (D.data,x)
  have h₀ : c.engine.Done g b ξ (left m I J) D.L 0 :=
    Kernel.Done.start _ ⟨rfl,le_rfl,le_rfl⟩ hd.1
  have hw' := hw.trans c.engine.small
  have h₁ := ((h₀.cols hi hw').tr hi hw').expr.1
  have ha : Small g b (pick D.L W)ᵀ := (hd.1.submatrix _ _).transpose
  obtain ⟨Y,hy,hY,hh⟩ := ThinOut.all_ok c.panels ha hw c.broad hi c.pos
  have he : Meets ((Code.fst : Code (Both (Input m I J) (Mat W I)) _).run (height g)
      (ξ,(pick D.L W)ᵀ)) ξ 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ha' := c.allowance
  refine ⟨Y,(Fintype.card_coe Y).le.trans hy,hY,
    (hh.withData (g := fun _ => .fst) h₁ he).weaken (by omega) ?_⟩
  exact max_le (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)) (Nat.zero_le _)

omit [DecidableEq I] [Fintype I] [Online.Address I] [Online.Numbered I] in
theorem cols_ok (hd : D.Small g b) (x : Fin m → K)
    (hj : Fintype.card J ≤ s*s) (hw : Fintype.card W ≤ s) :
    ∃ Z : Finset J, Fintype.card Z ≤ s ∧
      space (axes K W * D.R) Z = (axes K W * D.R).mulVecLin.range ∧
      Holds (c.cols W I hj) (height g) (D.data,x) (D.data,x) Z
        (8*w) (panelPeak s n H G H' b) := by
  let ξ : Input m I J K := (D.data,x)
  have h₀ : c.engine.Done g b ξ (right m I J) D.R 0 :=
    Kernel.Done.start _ ⟨rfl,le_rfl,le_rfl⟩ hd.2.2
  have h₁ := ((h₀.rows (hw.trans c.engine.small) hj).atMost (by decide : 1 ≤ 2)).expr.1
  have ha := hd.2.2.submatrix ((↑) : W → Line m) id
  obtain ⟨Z,hz,hZ,hh⟩ := ThinOut.all_ok c.panels ha hw c.broad hj c.pos
  have he : Meets ((Code.fst : Code (Both (Input m I J) (Mat W J)) _).run (height g)
      (ξ,D.R.submatrix ((↑) : W → Line m) id)) ξ 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ha' := c.allowance
  rw [axes_mul]
  refine ⟨Z,(Fintype.card_coe Z).le.trans hz,hZ,
    (hh.withData (g := fun _ => .fst) h₁ he).weaken (by omega) ?_⟩
  exact max_le (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)) (Nat.zero_le _)

end Rig
end Rank2.PivotLocal
