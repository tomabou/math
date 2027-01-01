import FastLDMI.TS2.Sparse.Types

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Sparse

open Compress Projection Refill
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r x : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)} {d : Axis V}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {ρ : Fin l → V} {α : V ≃ Fin n} {δ : MM.Bank}

variable {mix : Fin n → Fin l → K} {Z : Patch V K m}
    {W : Matrix V (Fin m) K}

def effect (α : V ≃ Fin n) (ρ : Fin l → V) (π : V → Fin m) (mix : Fin n → Fin l → K)
    (X : Matrix (Fin m) (Fin m) K) :=
  ((Matrix.of mix) * X.submatrix (π ∘ ρ) id).submatrix α id

structure Map (R : Finset V) (β : Matrix V V K) (α : V ≃ Fin n)
    (ρ : Fin l → V) (mix : Fin n → Fin l → K) : Prop where
  inject : Function.Injective ρ
  image : univ.image ρ = R
  matrix : ∀ i j, mix i j = β (α.symm i) (ρ j)

theorem Map.eval (z : Map R β α ρ mix) (π : V → Fin m) (X : Matrix (Fin m) (Fin m) K)
    (p : V) (i : Fin m) :
    effect α ρ π mix X p i = ∑ j ∈ R, β p j * X (π j) i := by
  rw [←z.image,sum_image z.inject.injOn]
  simp only [effect,submatrix_apply,Matrix.mul_apply,of_apply,z.matrix,
    Function.comp_apply,Equiv.symm_apply_apply,id_eq]

theorem Map.linear (z : Map R β α ρ mix) (π : V → Fin m)
    (X : Matrix (Fin m) (Fin m) K) (e : Fin m → V) (p : V) :
    lift e (effect α ρ π mix X p) = Compress.tail R (β p) (Refill.lifted e π X) := by
  funext i
  simp only [Projection.lift,Compress.tail,Refill.lifted,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,z.eval,of_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc ..

theorem Map.only (z : Map R β α ρ mix) (s₀ : s.Valid) (p₀ : p ∉ Core s h R)
    (u : Refill.Tail s h R w B f e π D X) (q : Function.Injective e)
    (r : effect α ρ π mix X p k ≠ 0) : e k ∈ Rim s h := by
  by_contra n
  apply r
  rw [←lift_here q (effect α ρ π mix X p) k,z.linear]
  exact (u.signal p p₀).supp _ (e k)
    (fun m => n ((u.top p p₀).1.room s₀ m))

end Sparse

end
end FastLDMI.TS2
