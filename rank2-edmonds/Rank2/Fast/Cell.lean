import Rank2.Fast.Contract
import Rank2.Auto.Sums
import Rank2.Assembly.Compose

/-! Basic scalar arithmetic with explicit loose height budgets. These
estimates are for *fixed* sums, not for a chain of length proportional
to the input size. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}

open Code
variable [DecidableEq K] {A : Wire} {a : A K} {p q : Code A Scalar} {x y : K}

def Cell (g : Gauge K) (p : Code A Scalar) (a : A K) (x : K) (w h : ℕ) :=
  Meets (p.run (height g) a) x w h ∧ height g x ≤ h

theorem Cell.relax (hp : Cell g p a x w h) (hw : w ≤ u) (hh : h ≤ v) :
    Cell g p a x u v := ⟨hp.1.weaken hw hh,hp.2.trans hh⟩

theorem Cell.zero (g : Gauge K) (a : A K) : Cell g (.lit false) a 0 1 2 :=
  ⟨⟨rfl,le_rfl,height_zero _⟩,height_zero _⟩

theorem Cell.one (g : Gauge K) (a : A K) : Cell g (.lit true) a 1 1 2 :=
  ⟨⟨rfl,le_rfl,height_one _⟩,height_one _⟩

theorem Cell.add (hp : Cell g p a x w h) (hq : Cell g q a y u b) :
    Cell g (.add p q) a (x+y) (w+(u+1)) (h+b+3) := by
  have he := height_add hp.2 hq.2
  exact ⟨op_meets .add hp.1 hq.1 (by omega) (by omega) he,he⟩

theorem Cell.sub (hp : Cell g p a x w h) (hq : Cell g q a y u b) :
    Cell g (.sub p q) a (x-y) (w+(u+1)) (h+b+3) := by
  have he := height_sub hp.2 hq.2
  exact ⟨op_meets .sub hp.1 hq.1 (by omega) (by omega) he,he⟩

theorem Cell.mul (hp : Cell g p a x w h) (hq : Cell g q a y u b) :
    Cell g (.mul p q) a (x*y) (w+(u+1)) (h+b+2) := by
  obtain ⟨_,hx⟩ := Fits.of_height hp.2
  obtain ⟨_,hy⟩ := Fits.of_height hq.2
  have he := (hx.mul hy).height_le
  exact ⟨op_meets .mul hp.1 hq.1 (by omega) (by omega) he,he⟩

variable {I : Type} {f : I → Code A Scalar} {z : I → K}

theorem Cell.sumList (l : List I) (hp : ∀ i, Cell g (f i) a (z i) w h) :
    Cell g (Code.sumList f l) a (l.map z).sum ((w+1)*l.length+1) ((h+3)*l.length+2) := by
  induction l with
  | nil => simpa [Code.sumList] using Cell.zero g a
  | cons i l ih =>
    rw [Code.sumList,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_succ]
    exact ((hp i).add ih).relax (by omega) (by omega)

theorem Cell.sum [Fintype I] [Online.Address I] (hp : ∀ i, Cell g (f i) a (z i) w h) :
    Cell g (fixedSum f) a (∑ i, z i) ((w+1)*Fintype.card I+1) ((h+3)*Fintype.card I+2) := by
  simpa only [fixedSum,OnlineLocal.sum_ordered,Online.length_ordered,Finset.card_univ] using
    Cell.sumList (Online.ordered Finset.univ) hp

def pow (p : Code A Scalar) : ℕ → Code A Scalar
  | 0 => .lit true
  | n+1 => .mul p (pow p n)

theorem Cell.pow (hp : Cell g p a x w h) (k : ℕ) :
    Cell g (Fast.pow p k) a (x^k) ((w+1)*k+1) ((h+2)*k+2) := by
  induction k with
  | zero => simpa [Fast.pow] using Cell.one g a
  | succ k ih =>
    rw [Fast.pow,pow_succ',Nat.mul_succ,Nat.mul_succ]
    exact (hp.mul ih).relax (by omega) (by omega)

theorem Cell.table [Fintype I] (hf : ∀ i, Cell g (f i) a (z i) w h) :
    Meets ((Code.tab f).run (height g) a) z (Fintype.card I*(w+2)) h ∧
      ∀ i, height g (z i) ≤ h :=
  ⟨Code.tab_meets (fun i => (hf i).1),fun i => (hf i).2⟩

theorem Cell.vector {f : Fin n → Code A Scalar} {z : Fin n → K}
    (hf : ∀ i, Cell g (f i) a (z i) w h) :
    Meets ((Code.tab f).run (height g) a) z (n*(w+2)) h ∧ Stage.Bounded g h z := by
  simpa only [Fintype.card_fin,Stage.Bounded] using Cell.table hf

end Rank2.Fast

