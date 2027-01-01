import FastLDMI.World.Separate
import FastLDMI.Numeric.Motion

/-!
# Distance labels that survive the removal of empty positions

The two triangle inequalities are sufficient. A label need not be
realized by a retained vertex. In particular a point inside an edge
needs no new index. All lengths in this directory are in table units.
-/
open Finset LDMI Matrix
open scoped Matrix
namespace FastLDMI.Distance
open Numeric Arbor Polar
noncomputable section
variable {T W V I K : Type} {B C : Tree T W}

abbrev Point (B : Tree T W) := ↥B.verts → ℕ

def point (B : Tree T W) (d : W → ℕ) : Point B := fun i => d i.val

def delta (x y : ℕ) := max (x-y) (y-x)
def dist (B : Tree T W) (a b : Point B) : ℕ := univ.sup fun i => delta (a i) (b i)
def fare (B : Tree T W) (a b : Point B) : ℤ := dist B a b

variable {a b c : Point B} {x y z : W} {r : ℕ} {d e : W → ℕ}

theorem dist_le : dist B a b ≤ r ↔ ∀ i, a i ≤ b i + r ∧ b i ≤ a i + r := by
  simp only [dist,Finset.sup_le_iff,mem_univ,forall_const,delta]
  exact forall_congr' fun _ => by omega

theorem le_dist (a b : Point B) (i : ↥B.verts) : a i ≤ b i + dist B a b :=
  (dist_le.mp le_rfl i).1

theorem dist_comm (a b : Point B) : dist B a b = dist B b a := by
  simp only [dist,delta,max_comm]

@[simp] theorem dist_self (a : Point B) : dist B a a = 0 := by
  exact Nat.eq_zero_of_le_zero (dist_le.mpr fun i => by simp)

theorem triangle (a b c : Point B) : dist B a c ≤ dist B a b + dist B b c := by
  apply dist_le.mpr; intro i
  have := dist_le.mp (le_refl (dist B a b)) i
  have := dist_le.mp (le_refl (dist B b c)) i
  omega

theorem positive (u : a ≠ b) : 0 < fare B a b := by
  rw [fare]
  by_contra h
  exact u (funext fun i => by
    have := dist_le.mp (le_refl (dist B a b)) i
    omega)

theorem comm (B : Tree T W) (x y : W) : B.metric x y = B.metric y x := by
  unfold Tree.metric
  exact sum_congr rfl fun i _ => by simp only [Tree.split,ne_comm]

structure Label (B : Tree T W) (d : W → ℕ) : Prop where
  upper : ∀ ⦃v⦄, v ∈ B.verts → ∀ ⦃w⦄, w ∈ B.verts → d v ≤ d w + B.metric w v
  lower : ∀ ⦃v⦄, v ∈ B.verts → ∀ ⦃w⦄, w ∈ B.verts → B.metric v w ≤ d v + d w

theorem genuine (B : Tree T W) (x : W) : Label B (B.metric x) :=
  ⟨fun _ _ _ _ => B.metric_triangle ..,fun v _ w _ => by
    rw [comm B x v]; exact B.metric_triangle ..⟩

theorem Label.from (h : Label B d) (i : x ∈ B.verts) (w : d x = 0) (j : y ∈ B.verts) :
    d y = B.metric x y := by
  have := h.upper j i
  have := h.lower i j
  omega

theorem Label.anchor (h : Label B d) (k : Label B e) (i : x ∈ B.verts) (w : d x = 0) :
    dist B (point B d) (point B e) = e x := by
  apply le_antisymm
  · apply dist_le.mpr
    intro j
    have u := k.lower i j.property
    have v := k.upper j.property i
    simp only [point,h.from i w j.property]; omega
  have u := (dist_le.mp (le_refl (dist B (point B d) (point B e))) ⟨x,i⟩).2
  simpa [point,w] using u

theorem same_iff : point B d = point B e ↔ ∀ i ∈ B.verts, d i = e i :=
  ⟨fun v i h => congrFun v ⟨i,h⟩,fun v => funext fun i => v _ i.property⟩

abbrev MatrixD (V W : Type) := V → W → ℕ

def sites (B : Tree T W) (D : MatrixD V W) (i : V) := point B (D i)

structure Grid (B : Tree T W) (t : Finset T) (D : MatrixD (Axes T I) W) : Prop where
  label : ∀ i, Label B (D i)
  live : ∀ i ∈ t, D (.inl i) (B.pos i) = 0

end
end FastLDMI.Distance
