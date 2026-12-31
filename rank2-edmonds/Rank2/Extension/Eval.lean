import Rank2.Extension.Wire
import Rank2.Prepare

/-! Height-free rules for small positive characteristic. Used exclusively
in the branch where the field has no embedding in the rationals. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {c : ℕ} {k : Kit I}
  {A B C : Wire}
open Code

def Eval (p : Code A B) (x : A K) (y : B K) (w : ℕ) :=
  (exec p x).val = y ∧ (exec p x).work ≤ w

namespace Eval
variable {p : Code A B} {x : A K} {y : B K} {z : C K} {w w' u H : ℕ}

theorem of_meets (h : Meets (p.run (height (none : Gauge K)) x) y w H) :
    Eval p x y w := ⟨h.1,h.2.1⟩

theorem weak (h : Eval p x y w) (hw : w ≤ u) : Eval p x y u :=
  ⟨h.1,h.2.trans hw⟩

theorem seq {q : Code B C} (h : Eval p x y w) (g : Eval q y z w') :
    Eval (Code.seq p q) x z (w+w') := by
  unfold Eval exec at *
  rw [Code.run,bind_val,bind_work,h.1]
  exact ⟨g.1,Nat.add_le_add h.2 g.2⟩

theorem keep {q : Code (Both A B) C} (h : Eval p x y w) (g : Eval q (x,y) z w') :
    Eval (Code.keep p q) x z (w+w') := by
  unfold Eval exec at *
  rw [Code.run,bind_val,bind_work,h.1]
  exact ⟨g.1,Nat.add_le_add h.2 g.2⟩

theorem pair {q : Code A C} (h : Eval p x y w) (g : Eval q x z w') :
    Eval (Code.pair p q) x (y,z) (w+w') := by
  unfold Eval exec at *
  simp only [Code.run,bind_val,bind_work,h.1,g.1,Run.pure,add_zero,true_and]
  exact Nat.add_le_add h.2 g.2

theorem call {D : Wire} {q : Code A C} {r : Code (Both B C) D} {d : D K}
    (h : Eval p x y w) (g : Eval q x z w') (a : Eval r (y,z) d u) :
    Eval (Code.call r p q) x d (w+w'+u) :=
  (h.pair g).seq a

theorem cond {t : Code A Flag} {q : Code A B} {f : Bool} (ht : Eval t x f w)
    (hh : Eval (if f then p else q) x y w') :
    Eval (Code.cond t p q) x y (w+(1+w')) := by
  unfold Eval exec at *
  cases f <;>
    simp only [Bool.false_eq_true,↓reduceIte,Code.run,bind_val,bind_work,ht.1,step] at hh ⊢ <;>
    exact ⟨hh.1,Nat.add_le_add ht.2 (Nat.add_le_add_left hh.2 _)⟩

theorem table {ι : Type} [Fintype ι] {t : ι → Code A B} {v : ι → B K}
    (h : ∀ i, Eval (t i) x (v i) w) : Eval (.tab t) x v (Fintype.card ι * (w+2)) := by
  unfold Eval exec at *
  rw [Code.run]
  refine ⟨funext fun i => (h i).1,?_⟩
  change ∑ i, ((Code.run _ (t i) x).work + 2) ≤ _
  exact (Finset.sum_le_sum fun i _ => Nat.add_le_add_right (h i).2 2).trans (by simp)

end Eval

structure Kernels (I : Type) where
  times : MM.Product I I I
  pivot : Elim.Solve I I

structure Ready (k : Kernels I) (w : ℕ) : Prop where
  positive : 0 < Fintype.card I
  big : 2 ≤ w
  area : 13*(Fintype.card I*Fintype.card I) ≤ w
  times (K : Type) [Field K] [DecidableEq K] (A B : Sq I K) : Eval k.times (A,B) (A*B) w
  pivot (K : Type) [Field K] [DecidableEq K] (A : Sq I K) :
    ∃ P, Eval k.pivot A (Matrix.rank A,P) w ∧ Elim.Pivot A (Matrix.rank A) P

omit [DecidableEq I] in
theorem ready {w t H G N : ℕ} {k : Kernels I} (hn : 0 < Fintype.card I)
    (hm : MM.Valid k.times t H) (hg : Elim.Gauss k.pivot w N G) :
    Ready k (2 + 13*(Fintype.card I*Fintype.card I) + w + t) := by
  refine ⟨hn,by omega,by omega,?_,?_⟩
  · intro K _ _ A B
    have hp (M : Sq I K) : Panel none 1 0 M :=
      ⟨one_ne_zero,ValidScale.one _,fun _ _ => ⟨one_ne_zero,ValidScale.one _, fun _ h => by cases h⟩⟩
    have h := (hm K none (hp A) (hp B)).1
    exact (Eval.of_meets h).weak (by omega)
  · intro K _ _ A
    obtain ⟨r,P,hr,hp⟩ := hg K none 0 A (fun _ _ => le_rfl)
    rw [← hp.rank] at hr hp
    exact ⟨P,(Eval.of_meets hr).weak (by omega),hp⟩

end Rank2.Extension
