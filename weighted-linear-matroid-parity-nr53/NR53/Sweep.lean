import NR53.Reindex

/-! The actual (smaller) table after simultaneous elimination. The
second leg of a retained private pair remains its coordinate vector. -/
set_option autoImplicit false
noncomputable section
namespace NR53
open Matrix Finset CrossInverse Neat
variable {F : Type} [Field F] {r p h k e : ℕ}
  {A : Mat F (r+h+h) (p+h)} {D : Prices (r+h+h) e}
  {B : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F}
  {f : Fin (r+k) → Fin (r+h)} {g : Fin k → Fin h}

structure Sweep (A : Mat F (r+h+h) (p+h)) (D : Prices (r+h+h) e)
    (B : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F)
    (f : Fin (r+k) → Fin (r+h)) (g : Fin k → Fin h) : Prop where
  neat : Neat A
  loc : D.located (required A)
  cross : CrossInverse (D.face (required A)) B
  names : Renaming B f g

def swept (A : Mat F (r+h+h) (p+h)) (D : Prices (r+h+h) e)
    (B : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F)
    (f : Fin (r+k) → Fin (r+h)) (g : Fin k → Fin h) : Mat F (r+k+k) (p+k) :=
  (D.project (required A) B * A).submatrix (glue f g)
    (fun j => (glue id g j.1, j.2))

namespace Sweep
variable (s : Sweep A D B f g)
include s

theorem all : Labels (retained B) (glue f g) := s.names.front.join s.names.tail

theorem tail (j : Fin h) :
    Fin.natAdd (r+h) j ∉ used B ↔ ∃ i, g i = j :=
  (s.cross.back_retained s.loc s.neat.bipartite j).symm.trans (s.names.tail.range j)

theorem size : k + (used B).card = h := by
  rw [← s.names.tail.card]
  exact (s.cross.sizes s.loc s.neat.bipartite).1

omit s in
theorem col (j : Fin (p+k)) (l : Bool) :
    (swept A D B f g).col (j,l) =
      squeeze D (required A) B (glue f g) (A.col (glue id g j,l)) := rfl

theorem unit (j : Fin h) :
    squeeze D (required A) B (glue f g) (A.col (Fin.natAdd p j,true)) =
      fun x => if glue f g x = Fin.natAdd (r+h) j then 1 else 0 := by
  let v := A.col (Fin.natAdd p j,true)
  have z (i) (hi : i ∈ used Bᵀ) : v i = 0 := by
    rw [show v i = A i _ by rfl,s.neat.value]
    exact ite_eq_right (fun (eq : i = Fin.natAdd (r+h) j) => disjoint_left.mp (s.cross.sides s.loc s.neat.bipartite).2
      hi (eq.symm ▸ tail_mem (r+h) j))
  funext x
  change (D.project (required A) B *ᵥ v) (glue f g x) = _
  rw [s.loc.fixes s.cross z]
  exact s.neat.value _ _

theorem row (j : Fin k) (i : Fin (p+k)) (l : Bool) :
    swept A D B f g (Fin.natAdd (r+k) j) (i,l) =
      A (Fin.natAdd (r+h) (g j)) (glue id g i,l) := by
  simp only [swept,submatrix_apply,glue_right,Matrix.mul_apply,
    s.loc.unchanged s.cross s.neat.bipartite (tail_mem (r+h) (g j))]
  simp [Matrix.one_apply,ite_mul]

theorem neat_out : Neat (swept A D B f g) := by
  constructor
  · constructor
    · intro j
      rw [Sweep.col,glue_right,s.unit]
      funext x
      have t := s.all.inj.eq_iff (a := x) (b := Fin.natAdd (r+k) j)
      rw [glue_right] at t
      simp [t,Pi.single_apply]
    · intro j i l nz
      rw [s.row] at nz
      exact (glue_inj (Function.injective_id (α := Fin p)) s.names.tail.inj)
        ((s.neat.own _ _ _ nz).trans (glue_right _ _ j).symm)
  · intro j i
    rw [s.row,s.neat.blank]

theorem done (ρ : Fin e → Fin e) :
    ((D.fold ρ).reindex (glue f g)).face (required (swept A D B f g)) = 0 := by
  ext x z
  induction z using Fin.addCases with
  | left j => simp [Prices.face,required]
  | right j =>
    have t := congrArg (fun M : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F =>
      M (glue f g x) (Fin.natAdd (r+h) (g j))) (s.loc.cleared s.cross)
    simp only [Prices.face,of_apply,Matrix.zero_apply,Matrix.mul_apply,required_last] at t
    simp only [Prices.face,of_apply,Matrix.zero_apply,required_last,swept,submatrix_apply,
      Prices.reindex,Function.comp_apply,glue_right,Matrix.mul_apply]
    exact t

end Sweep
end NR53
