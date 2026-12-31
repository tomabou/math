import Rank2.Linear
import Rank2.Pencil

/-! Matrix array access. An entry lookup pays for both indices and both
reads. In addition to cell costs, construction pays for row handles. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Run

variable {I J S : Type} {K : Type} [Field K] {A : Wire}
  {g : Gauge K} {d : K} {b c w H : ℕ} {M : Matrix I J K}

/-- Uniform denominator and height across a matrix, even for empty dimensions. -/
structure Panel (g : Gauge K) (d : K) (b : ℕ) (M : Matrix I J K) : Prop where
  pos : d ≠ 0
  bound : ValidScale g b d
  entry : ∀ i j, Fits g d b (M i j)

theorem Panel.mono (hp : Panel g d b M) (h : b ≤ c) : Panel g d c M :=
  ⟨hp.pos, hp.bound.mono h,
    fun i j => (hp.entry i j).mono h⟩

theorem Panel.height_le (hp : Panel g d b M) (i j) : height g (M i j) ≤ b+2 :=
  (hp.entry i j).height_le

theorem Panel.common [Fintype I] [Fintype J] (hm : ∀ i j, height g (M i j) ≤ b) :
    ∃ d, Panel g d (b * (Fintype.card I * Fintype.card J)) M := by
  obtain ⟨d,hp,hb,he⟩ := Fits.common (u := fun t : I × J => M t.1 t.2)
    (fun t => hm t.1 t.2)
  rw [Fintype.card_prod] at hb he
  exact ⟨d,hp,hb,fun i j => he (i,j)⟩

theorem Panel.mul [Fintype J] {e : K} {N : Matrix J S K}
    (hm : Panel g d b M) (hn : Panel g e c N) :
    Panel g (d*e) (b+c+Fintype.card J) (M*N) := by
  have hd := mul_ne_zero hm.pos hn.pos
  have hb : ValidScale g (b+c) (d*e) := hm.bound.mul hn.bound
  refine ⟨hd,hb.mono (Nat.le_add_right ..), ?_⟩
  intro i j
  rw [Matrix.mul_apply]
  exact Fits.sum hd hb (fun k => (hm.entry i k).mul (hn.entry k j))
    (by rw [Finset.card_univ]; exact Nat.lt_two_pow_self.le)

theorem Panel.sub {N : Matrix I J K} (hm : Panel g d b M) (hn : Panel g d b N) :
    Panel g d (b+1) (M-N) :=
  ⟨hm.pos,(hm.mono (Nat.le_succ _)).bound,fun i j => (hm.entry i j).sub (hn.entry i j)⟩

def Reads [DecidableEq K] (g : Gauge K) (p : Code A (Mat I J)) (x : A K)
    (M : Matrix I J K) (w H : ℕ) : Prop :=
  Meets (p.run (height g) x) (fun i j => M i j) w H

namespace Code
variable [Fintype I] [Fintype J]

def get (p : Code A (Mat I J)) (i : I) (j : J) : Code A Scalar :=
  (p.atIdx i).atIdx j

def matrix (f : I → J → Code A Scalar) : Code A (Mat I J) :=
  .tab fun i => .tab fun j => f i j

def matCost (i j w : ℕ) := i * (j * (w+2) + 2)

variable [DecidableEq K] {p : Code A (Mat I J)} {x : A K}

theorem get_meets (i : I) (j : J) (hp : Reads g p x M w H) :
    Meets ((get p i j).run (height g) x) (M i j) (w+4) H :=
  atIdx_meets j (atIdx_meets i hp)

theorem get_computes (i : I) (j : J)
    (hp : Reads g p x M w (b+2)) (hm : Panel g d b M) :
    Computes g (get p i j) x (M i j) (w+4) d b :=
  ⟨get_meets i j hp,hm.entry i j⟩

theorem matrix_meets {f : I → J → Code A Scalar}
    (hf : ∀ i j, Meets ((f i j).run (height g) x) (M i j) w H) :
    Reads g (matrix f) x M (matCost (Fintype.card I) (Fintype.card J) w) H :=
  tab_meets fun i => tab_meets (hf i)

theorem matrix_computes {f : I → J → Code A Scalar} (hd : d ≠ 0) (hb : ValidScale g b d)
    (hf : ∀ i j, Computes g (f i j) x (M i j) w d b) :
    Reads g (matrix f) x M (matCost (Fintype.card I) (Fintype.card J) w) (b+2) ∧
    Panel g d b M :=
  ⟨matrix_meets fun i j => (hf i j).1,hd,hb,fun i j => (hf i j).2⟩

end Code

theorem Reads.weaken [DecidableEq K] {p : Code A (Mat I J)} {x : A K} {w' H' : ℕ}
    (hp : Reads g p x M w H) (hw : w ≤ w') (hH : H ≤ H') : Reads g p x M w' H' :=
  Run.Meets.weaken hp hw hH

end Rank2
