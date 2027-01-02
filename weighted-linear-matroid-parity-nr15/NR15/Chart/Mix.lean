import NR15.Chart.Cell
import NR53.PeelArchive

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open NR53.Wedge NR53.Wedge.Spin.Fold NR53.Phys
variable {q : Fin n → F × F} {xs : List (Slip F (Fin n))}
    {μ : Fin n → Fin n} {i : Fin n} {f : Fin n → F}

def coordinates (a : Layout p S n) (q : Fin n → F × F) (j : Fin p) : Cell F :=
  let x := q (a.leg (j,false))
  let y := q (a.leg (j,true))
  (x.1,x.2,y.2,y.1)

theorem peer_invol (a : Layout p S n) : Function.Involutive a.peer := by
  intro j
  by_cases h : j ∈ Set.range a.leg
  · obtain ⟨⟨k,t⟩,rfl⟩ := h
    rw [Layout.peer_leg,Layout.peer_leg,Bool.not_not]
  rw [Layout.peer_other h,Layout.peer_other h]

theorem mix_one (p : Partners μ xs) (he : μ i = i) : totalMix μ xs i = (1,0) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨_,n,m⟩ := p z (.head _)
    have h : i ≠ μ z.center := by
      intro t
      rw [t,m] at he
      exact n he
    rw [totalMix,List.foldr_cons,mix,ite_eq_right h]
    exact ih (fun _ k => p _ (.tail _ k))

theorem mix_det (p : Partners μ xs) (v : Function.Involutive μ) (i : Fin n) :
    let u := totalMix μ xs
    (u i).1 * (u (μ i)).1 - (u i).2 * (u (μ i)).2 = 1 := by
  induction xs with
  | nil => simp [totalMix]
  | cons z xs ih =>
    have h := ih (fun _ k => p _ (.tail _ k))
    obtain ⟨_,ne,m⟩ := p z (.head _)
    change (mix μ z (totalMix μ xs) i).1 * (mix μ z (totalMix μ xs) (μ i)).1 -
      (mix μ z (totalMix μ xs) i).2 * (mix μ z (totalMix μ xs) (μ i)).2 = 1
    rw [← h]
    by_cases e : i = μ z.center
    · subst i
      simp only [mix,m,ite_eq_right ne,↓reduceIte,Spin.Fold.changed]
      ring
    by_cases t : μ i = μ z.center
    · have b := v.injective t
      subst i
      simp only [mix,ite_eq_right ne,↓reduceIte,Spin.Fold.changed]
      ring
    simp only [mix,ite_eq_right e,ite_eq_right t]

theorem det_coord (p : Partners a.peer xs) (j) :
    det2 (coordinates a (totalMix a.peer xs) j) = 1 := by
  have e := mix_det p (peer_invol a) (a.leg (j,false))
  rw [Layout.peer_leg] at e
  exact e

def leftMix (μ : Fin n → Fin n) (q : Fin n → F × F) (x : Fin n → F) (i : Fin n) :=
  (q i).1*x i + (q i).2*x (μ i)
def rightMix (μ : Fin n → Fin n) (q : Fin n → F × F) (x : Fin n → F) (i : Fin n) :=
  (q i).1*x i + (q (μ i)).2*x (μ i)

theorem mix_action (v : Function.Involutive μ) (q : Fin n → F × F)
    (B : Matrix (Fin n) (Fin n) F) (x : Fin n → F) :
    pairsAt μ B q *ᵥ x = leftMix μ q (B *ᵥ rightMix μ q x) := by
  funext i
  let g := fun j => ((q i).1*B i j+(q i).2*B (μ i) j)*(q (μ j)).2*x (μ j)
  let w := fun j => ((q i).1*B i j+(q i).2*B (μ i) j)*(q j).1*x j
  calc
    _ = ∑ j, (w j + g (μ j)) := by
      change (∑ j, pairsAt μ B q i j * x j) = _
      refine sum_congr rfl ?_
      intro j _
      dsimp only [w,g,pairsAt,Matrix.of_apply,termTwo]
      rw [v j]
      ring
    _ = ∑ j, (w j + g j) := by
      rw [sum_add_distrib,sum_add_distrib]
      exact congrArg (_ + ·) (Equiv.sum_comp v.toPerm g)
    _ = _ := by
      simp only [leftMix,mulVec,dotProduct,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by dsimp [w,g,rightMix]; ring

end NR15.Chart
