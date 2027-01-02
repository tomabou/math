import NR15.Flag.WedgeRead
import NR15.Tier.Contact

/-! Read the exact one-vector and two-vector responses of a collection of
side choices through an augmented alternating form. The test coordinates
never enter as real choices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf
open NR53 NR53.Wedge Module
variable {F I V : Type} [Field F] [AddCommGroup V] [Module F V]

abbrev Probe (F V : Type) [Field F] [AddCommGroup V] [Module F V] := V × Dual F V

def augment (A : Wedge.Form F V) : Wedge.Form F (Probe F V) where
  val := LinearMap.mk₂ F (fun x y => A.val x.1 y.1 + x.2 y.1 - y.2 x.1)
    (by intros; simp; abel)
    (by intros; simp [mul_add,mul_sub])
    (by intros; simp; abel)
    (by intros; simp [mul_add,mul_sub])
  alt := by intro x; simp [A.alt]

def original (F V : Type) [Field F] [AddCommGroup V] [Module F V] :
    V →ₗ[F] Probe F V := LinearMap.inl F V (Dual F V)

theorem restrict (A : Wedge.Form F V) : (augment A).pull (original F V) = A := by
  apply Wedge.Form.val_inj
  ext x y
  simp [Wedge.Form.pull,original,augment]

theorem compose (A : Wedge.Form F V) (x : Probe F V) :
    ((augment A).val x).comp (original F V) = A.val x.1 + x.2 := by
  ext y
  simp [original,augment]

def plain (u : I → Probe F V) (l : List I) := ∀ i ∈ l, (u i).2 = 0
theorem plain.word_push {u : I → Probe F V} {l : List I} (w : plain u l) :
    word F u l = push (original F V) (word F (Prod.fst ∘ u) l) := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    have m : original F V (u i).1 = u i := Prod.ext rfl (w i (by simp)).symm
    rw [word,word,map_mul,push_gen,Function.comp_apply,m,ih (fun j e => w j (by simp [e]))]

def table (A : Wedge.Form F V) (u : I → Probe F V) := matrixOf (augment A) u
theorem skew_table (A : Wedge.Form F V) (u : I → Probe F V) : Skew (table A u) :=
  fun i j => (augment A).skew (u i) (u j)

theorem plain.vacuum {u : I → Probe F V} {l : List I} (w : plain u l)
    (A : Wedge.Form F V) :
    pf (table A u) l = vac (A.C (word F (Prod.fst ∘ u) l)) := by
  rw [table,value,w.word_push,Wedge.Form.natural,restrict,vac_push]

theorem plain.pair {u : I → Probe F V} {l : List I} (w : plain u l)
    (A : Wedge.Form F V) (x y : I) :
    let e i := A.val (u i).1 + (u i).2
    let z := A.C (word F (Prod.fst ∘ u) l)
    pf (table A u) (l++[x,y]) =
      table A u x y * vac z + vac (cut (e x) (cut (e y) z)) := by
  rw [table,two,w.word_push,Wedge.Form.natural,restrict,vac_push,cut_push,cut_push,
      compose,compose,vac_push]
  rfl

end NR15.Flag.Pf
