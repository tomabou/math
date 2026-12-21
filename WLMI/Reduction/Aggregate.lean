import WLMI.Reduction.Gate
import WLMI.Algebra.Batch

/-! # Summing tensor columns without expanding one tensor per column -/
noncomputable section
namespace WLMI.Reduce
open Finset Model Model.Build
variable {K : Type} [Field K] {r n g m : ℕ}

def aggregate (x : Input K r n) (e : Fin m → Fin n) (b : Fin m → Bool) : Vector K (r*r) :=
  ∑ l, if b l then tensor x (e l) else 0

def columns (A : Tab K r n) (e : Fin (g*r) → Fin n) (b : Fin (g*r) → Bool) (l : Fin g) :
    Tab K r r :=
  fun i k => let u := finProdFinEquiv (l,k)
             if b u then A i (e u) else 0

def transposed (B : Tab K r n) (e : Fin (g*r) → Fin n) (l : Fin g) : Tab K r r :=
  fun k j => B j (e (finProdFinEquiv (l,k)))

def combine (T : Fin g → Tab K r r) : Vector K (r*r) :=
  fun u => ∑ l, T l (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2

theorem aggregate_eq (x : Input K r n) (e : Fin (g*r) → Fin n) (b : Fin (g*r) → Bool) :
    combine (fun l => MM.mul (columns x.1 e b l) (transposed x.2.1 e l)) =
      aggregate x e b := by
  unfold aggregate
  rw [← Equiv.sum_comp (finProdFinEquiv (m := g) (n := r)), Fintype.sum_prod_type]
  funext u
  simp only [combine,MM.mul,Finset.sum_apply]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  cases h : b (finProdFinEquiv (l,k)) <;> simp [columns,transposed,h,tensor]

variable [DecidableEq K]

abbrev Group (K : Type) (r n m : ℕ) := Input K r n × (Fin m → Fin n) × (Fin m → Bool)
abbrev Tile (K : Type) (r n g : ℕ) := Group K r n (g*r) × Fin g

def tileCode : Build K (fun z : Tile K r n g =>
    (columns z.1.1.1 z.1.2.1 z.1.2.2 z.2,transposed z.1.1.2.1 z.1.2.1 z.2))
    (3+r*(8+r*140)) := by
  apply limit
  · apply pair
    · apply table; apply table
      dsimp only [columns]
      apply branch
      · apply Build.read
        · scalar
        · apply MM.packIndex <;> scalar
      · apply Build.read
        · scalar
        · apply Build.read
          · scalar
          · apply MM.packIndex <;> scalar
      · exact atom .kzero
    · apply table; apply table
      unfold transposed
      apply Build.read
      · scalar
      · apply Build.read
        · scalar
        · apply MM.packIndex <;> scalar
  · norm_num; ring_nf; omega

def combineCode : Build K (fun T : Fin g → Tab K r r => combine T) (1+r*r*(6+g*70)) := by
  apply limit
  · apply table
    unfold combine
    apply MM.sigma
    apply Build.read
    · apply Build.read
      · scalar
      · apply MM.highIndex; scalar
    · apply MM.lowIndex; scalar
  · ring_nf; omega

def aggPrice (F : MM.Square) := 300 + MM.sqFactor F

def aggregateCode (F : MM.Square) (hr : 0 < r) (hg : 0 < g) :
    Build K (fun z : Group K r n (g*r) => aggregate z.1 z.2.1 z.2.2)
      (aggPrice F * (g*r) * r * MM.root r) := by
  let p := table (f := fun (z : Group K r n (g*r)) l =>
    MM.mul (columns z.1.1 z.2.1 z.2.2 l) (transposed z.1.2.1 z.2.1 l))
    (tileCode.seq (MM.square F hr le_rfl le_rfl le_rfl))
  apply ((p.seq combineCode).equal (g := fun z => aggregate z.1 z.2.1 z.2.2)
    (fun z => aggregate_eq z.1 z.2.1 z.2.2)).limit
  have a : 1 ≤ g := hg
  have b := Nat.le_mul_of_pos_right g hr
  have c := Nat.le_mul_of_pos_right (g*r) hr
  have d := Nat.le_mul_of_pos_left (r*r) hg
  have e := Nat.le_mul_of_pos_right (g*r*r) (by exact Nat.succ_pos _ : 0 < MM.root r)
  unfold aggPrice
  ring_nf at a b c d e ⊢
  omega

end WLMI.Reduce
