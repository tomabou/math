import Rank2.Fast.Product

/-! Truncated convolution, the affine part of a Newton step, and a
single root-to-leaf transfer. They all use slices of one convolution. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
variable {p q r : K[X]}
open Code

def sliced (f : Conv d n) (e : Fin m → Fin (2*n)) : Code (Args d n) (Point m) :=
  f.seq (fetch .arg e)

def initial (n : ℕ) (i : Fin n) : Fin (2*n) := i.castLE (by omega)
def lower (f : Conv d n) : Code (Args d n) (Point n) := sliced f (initial n)

def adjust (n : ℕ) : Code (Point n) (Point n) :=
  .tab fun j => .sub (.add (.lit (decide (j.val = 0))) (.lit (decide (j.val = 0)))) (atIdx .arg j)

variable [DecidableEq K] {z : Fin d → K} {f : Conv d n}

theorem sliced_ok (hf : Multiplies f w P) (hz : Stage.Alphabet g b z)
    (hp : Packed g h p) (hq : Packed g h q) (e : Fin m → Fin (2*n)) :
    Meets ((sliced f e).run (height g) (z,vec n p,vec n q))
      (fun i => (cut n p * cut n q).coeff (e i).val)
      (w+m*4) (P.eval (b+n+(h+2))) := by
  have hr := hf K g b _ z _ _ hz (hp.vec n) (hq.vec n)
  let a := conv (vec n p) (vec n q)
  have ha : Meets ((Code.arg : Code (Point (2*n)) _).run (height g) a) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (seq_meets hr (fetch_ok ha e)).weaken le_rfl (by omega)

theorem lower_ok (hf : Multiplies f w P) (hz : Stage.Alphabet g b z)
    (hp : Packed g h p) (hq : Packed g h q) :
    Meets ((lower f).run (height g) (z,vec n p,vec n q))
      (vec n (cut n (p*q))) (w+n*4) (P.eval (b+n+(h+2))) := by
  rw [(agree_cut n (p*q)).vec_eq, ← ((agree_cut n p).mul (agree_cut n q)).vec_eq]
  exact sliced_ok hf hz hp hq (initial n)

theorem adjust_ok (hp : Packed g h p) (n : ℕ) :
    Meets ((adjust n).run (height g) (vec n p))
      (vec n (cut n (1+1-p))) (n*8) (h+12) := by
  rw [(agree_cut n (1+1-p)).vec_eq]
  have he (j : Fin n) :
      Cell g (.lit (decide (j.val = 0))) (A := Point n) (vec n p) ((1 : K[X]).coeff j.val)
        1 2 := by
    by_cases hu : j.val = 0
    · simpa [hu] using (Cell.one g (A := Point n) (vec n p))
    · simpa [hu,coeff_one] using (Cell.zero g (A := Point n) (vec n p))
  have hr (j : Fin n) : Cell g (atIdx .arg j) (A := Point n) (vec n p)
      (p.coeff j.val) 2 (h+2) := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hp.vec n j⟩
  have entry (j : Fin n) : Cell g
      (.sub (.add (.lit (decide (j.val = 0))) (.lit (decide (j.val = 0)))) (atIdx .arg j))
      (A := Point n) (vec n p) (vec n (1+1-p) j) 6 (h+12) := by
    rw [vec,coeff_sub,coeff_add]
    exact (((he j).add (he j)).sub (hr j)).relax le_rfl (by omega)
  exact (Cell.vector entry).1

end Rank2.Fast

