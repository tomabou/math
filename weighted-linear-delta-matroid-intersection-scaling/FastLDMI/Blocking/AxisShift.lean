import FastLDMI.Blocking.ArrayRun
import FastLDMI.MM.Main
import LDMI.Reindex

/-! Principal pivot under an explicit physical ordering. Regularity
and the pointwise graph identity both transport through the same
finite coordinate bijection. -/

namespace FastLDMI.Blocking.AxisPivot
open LDMI Finset Emit MM MM.Schur

variable {U K : Type} [Field K] [DecidableEq U] [Fintype U]
    {A : LDMI.Mat U K} {n : ℕ} {B : Sq K n} {s : Finset U}
    {e : U ≃ Fin n} {axis : Axis U}
    {g : Kernels} {ε R T C D : ℝ}

def pack (e : U ≃ Fin n) (A : LDMI.Mat U K) : Sq K n :=
  Matrix.of fun i j => A (e.symm i) (e.symm j)

def unpack (e : U ≃ Fin n) (B : Sq K n) : LDMI.Mat U K :=
  fun i j => B (e i) (e j)

def mark (e : U ≃ Fin n) (s : Finset U) := fun i => decide (e.symm i ∈ s)

omit [Field K] [Fintype U] in
theorem chosen (e : U ≃ Fin n) (s : Finset U) : mask (mark e s) = s.image e := by
  ext i
  rw [mem_mask,mark,decide_eq_true_eq,mem_image]
  exact ⟨fun h => ⟨_,h,e.apply_symm_apply _⟩,by rintro ⟨j,h,rfl⟩; simpa⟩

theorem regular (e : U ≃ Fin n) (s : Finset U) (A : LDMI.Mat U K) :
    Reg (pack e A) (mask (mark e s)) ↔ Reg A s := by
  rw [chosen]
  exact reg_image e.injective (by simp [pack])

omit [DecidableEq U] [Fintype U] in
theorem alt (e : U ≃ Fin n) (a : Alt A) : Alt (pack e A) :=
  ⟨fun _ => a.diag _,fun _ _ => a.skew _ _⟩

omit [DecidableEq U] [Fintype U] in
theorem restored (e : U ≃ Fin n) (b : Alt B) : Alt (unpack e B) :=
  ⟨fun _ => b.diag _,fun _ _ => b.skew _ _⟩

omit [DecidableEq U] in
theorem packed_mv (e : U ≃ Fin n) (A : LDMI.Mat U K) (x : U → K) :
    LDMI.mv (pack e A) (x ∘ e.symm) = LDMI.mv A x ∘ e.symm := by
  funext i
  exact Fintype.sum_equiv e.symm _ _ (fun j => rfl)

omit [DecidableEq U] in
theorem unpacked_mv (e : U ≃ Fin n) (B : Sq K n) (x : U → K) (i : U) :
    LDMI.mv (unpack e B) x i = LDMI.mv B (x ∘ e.symm) (e i) := by
  unfold LDMI.mv
  exact Fintype.sum_equiv e _ _ (fun j => by simp [unpack])

omit [Field K] [Fintype U] in
theorem exchange (e : U ≃ Fin n) (s : Finset U) (x y : U → K) :
    swapOn (mask (mark e s)) (x ∘ e.symm) (y ∘ e.symm) = swapOn s x y ∘ e.symm := by
  ext i; simp [swapOn,mark]

theorem transport (h : Pivot (pack e A) (mask (mark e s)) B) :
    Pivot A s (unpack e B) := by
  intro x
  have k := h (x ∘ e.symm)
  rw [packed_mv,exchange,exchange] at k
  funext i
  rw [unpacked_mv,k,Function.comp_apply,e.symm_apply_apply]

structure ResultOK (A : LDMI.Mat U K) (s : Finset U) (z : Bool × LDMI.Mat U K) : Prop where
  regular : z.1 = true ↔ Reg A s
  swap : z.1 = true → Pivot A s z.2
  alternating : Alt A → z.1 = true → Alt z.2

theorem transfer {z : Bool × Sq K n}
    (h : PivotResult (pack e A) (mark e s) z) :
    ResultOK A s (z.1,unpack e z.2) :=
  ⟨h.regular.trans (regular ..),fun b => transport (h.swap b),
    fun a b => restored e (h.alternating (alt e a) b)⟩

end FastLDMI.Blocking.AxisPivot
