import Curves
import Activate

/-! # Explicit univariate degree budgets for every type of test -/

open RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {I F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {d r : ℕ}

/-- A nonzero value stays nonzero except at at most d points
on any given line. Singularities count as exceptional points. -/
def Budget (d : ℕ) (P : (I → F) → Prop) := ∀ (z w : I → F) (c : F), P (z + c • w) →
    ExceptAtMost d (fun t : F => P (z + t • w))

namespace Budget
variable {P Q : (I → F) → Prop}

theorem and (a : Budget d P) (b : Budget r Q) : Budget (d+r) (fun x => P x ∧ Q x) :=
  fun z w c h => (a z w c h.1).and (b z w c h.2)

theorem widen (a : Budget d P) (le : d ≤ r) : Budget r P :=
  fun z w c h => (a z w c h).widen le

theorem finite {J : Type*} [Fintype J] {R : J → (I → F) → Prop}
    (h : ∀ j, Budget d (R j)) :
    Budget (Fintype.card J * d) (fun x => ∀ j, R j x) :=
  fun z w c a => ExceptAtMost.finite (fun j => h j z w c (a j))

theorem imp (A : Prop) (h : Budget d P) : Budget d (fun x => A → P x) := by
  intro z w c a
  by_cases u : A
  · exact (h z w c (a u)).mono fun _ v _ => v
  · exact ExceptAtMost.all fun _ h => (u h).elim

end Budget

/-- At regular points, the numerator differs by a nonzero scalar. -/
def Num (D : F → Prop) (d : ℕ) (f : F → M) :=
  ∃ g : F → M, Curve d g ∧ ∀ t, D t → ∃ a : F, a ≠ 0 ∧ g t = a • f t

namespace Num
variable {D : F → Prop}

theorem fixed (u : M) : Num D 0 (fun _ => u) :=
  ⟨_,Curve.const u,fun _ _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩⟩

theorem map (f : M →ₗ[F] N) {g : F → M} (hg : Num D d g) :
    Num D d (fun t => f (g t)) := by
  obtain ⟨_,cg,ag⟩ := hg
  refine ⟨_,Curve.map f cg,?_⟩
  intro t ok
  obtain ⟨a,na,eq⟩ := ag t ok
  exact ⟨a,na, by rw [eq,map_smul]⟩

theorem apply {A : F → M →ₗ[F] N} {g : F → M} (hA : Num D d A) (hg : Num D r g) :
    Num D (d+r) (fun t => A t (g t)) := by
  obtain ⟨_,cA,aA⟩ := hA
  obtain ⟨_,cg,ag⟩ := hg
  refine ⟨_,cA.apply cg,?_⟩
  intro t ok
  obtain ⟨a,na,eq⟩ := aA t ok
  obtain ⟨b,nb,ez⟩ := ag t ok
  exact ⟨a*b,mul_ne_zero na nb, by rw [eq,ez,LinearMap.smul_apply,map_smul,smul_smul]⟩

theorem nz {g : F → M} {c : F} (hg : Num D d g) (ok : ExceptAtMost r D)
    (hc : D c) (hn : g c ≠ 0) : ExceptAtMost (r+d) (fun t => D t ∧ g t ≠ 0) := by
  obtain ⟨u,cu,au⟩ := hg
  obtain ⟨a,na,e⟩ := au c hc
  have nz : u c ≠ 0 := by rw [e]; exact smul_ne_zero na hn
  apply (ok.and (cu.nz nz)).mono
  rintro t ⟨ht,nt⟩
  obtain ⟨b,_,eq⟩ := au t ht
  exact ⟨ht, fun n => nt (by rw [eq,n,smul_zero])⟩

end Num

namespace Net
variable [Fintype I] (p : Net I F)

abbrev dim (I : Type*) [Fintype I] := Fintype.card I * 2

theorem dimension : Module.finrank F (Space I F) = dim I := by
  simp [Space,V,Module.finrank_pi_fintype,Module.finrank_prod,dim]

theorem curveData (z w : I → F) :
    ∃ (g : F → F) (U : F → Module.End F (Space I F)),
    Curve (dim I) g ∧ Curve (dim I) U ∧
    (∀ t, p.OK (z+t • w) ↔ g t ≠ 0) ∧
    (∀ t, p.OK (z+t • w) → U t = g t • p.K (z+t • w)) := by
  have eq (t : F) : p.D (z+t • w) = p.D z + t • (-(X w * p.C)) := by
    simp [D, X_add, X_smul, add_mul]
    abel
  simp only [OK,K,eq]
  rw [← dimension (F := F)]
  exact curveInverse _ _

theorem budget_ok : Budget (dim I) p.OK := by
  intro z w c h
  obtain ⟨g,_,dg,_,ok,_⟩ := p.curveData z w
  exact (dg.nz ((ok c).mp h)).mono fun t ht => (ok t).mpr ht

theorem num_K (z w : I → F) :
    Num (fun t : F => p.OK (z+t • w)) (dim I) (fun t => p.K (z+t • w)) := by
  obtain ⟨g,U,_,du,ok,h⟩ := p.curveData z w
  exact ⟨U,du,fun t ht => ⟨_,(ok t).mp ht,h t ht⟩⟩

omit [Fintype I] in
theorem curve_X (z w : I → F) : Curve 1 (fun t : F => X (z+t • w)) := by
  simp only [X_add,X_smul]
  exact Curve.affine _ _

theorem num_h (z w : I → F) :
    Num (fun t : F => p.OK (z+t • w)) (dim I+1) (fun t => p.h (z+t • w)) := by
  have n : Num (fun t : F => p.OK (z+t • w)) 1 (fun t => X (z+t • w) p.b) :=
    ⟨_,(curve_X z w).apply (Curve.const _),
      fun _ _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩⟩
  exact Num.map p.a ((p.num_K z w).apply n)

theorem num_b (z w : I → F) (i : I) :
    Num (fun t : F => p.OK (z+t • w)) (dim I+1)
      (fun t => (p.move (z+t • w)).b i) := by
  obtain ⟨g,U,dg,du,ok,h⟩ := p.curveData z w
  have s := Curve.map (LinearMap.toSpanSingleton F _ p.b) dg
  have u := Curve.map p.C ((du.mul (curve_X z w)).apply (Curve.const p.b))
  refine ⟨_,Curve.map (pr i) ((s.widen (Nat.le_succ _)).add u),?_⟩
  intro t ht
  refine ⟨g t,(ok t).mp ht,?_⟩
  rw [h t ht,smul_mul_assoc,LinearMap.smul_apply,map_smul,
    LinearMap.toSpanSingleton_apply,← smul_add,map_smul]
  rfl

theorem budget_h : Budget (dim I+(dim I+1)) p.ScalarTest :=
  fun z w c h => (p.num_h z w).nz (p.budget_ok z w c h.1) h.1 h.2

theorem budget_b (i : I) :
    Budget (dim I+(dim I+1)) (fun x => p.OK x ∧ (p.move x).In i) :=
  fun z w c h => (p.num_b z w i).nz (p.budget_ok z w c h.1) h.1 h.2

variable [DecidableEq I]

theorem num_row (z w : I → F) (i : I) :
    Num (fun t : F => p.OK (z+t • w)) (dim I)
      (fun t => (p.move (z+t • w)).row i) :=
  Num.map ((ins i).lcomp F F) (Num.map (p.a.compRight F) (p.num_K z w))

theorem num_H (z w : I → F) (i j : I) :
    Num (fun t : F => p.OK (z+t • w)) (dim I + (dim I + (dim I+1)))
      (fun t => (p.move (z+t • w)).H i j) :=
  (p.num_row z w i).apply (Num.map (pr i) (Num.map p.C
    ((p.num_K z w).apply (Num.map (ins j) (p.num_b z w j)))))

theorem budget_row (i : I) :
    Budget (dim I+dim I) (fun x => p.OK x ∧ (p.move x).Out i) :=
  fun z w c h => (p.num_row z w i).nz (p.budget_ok z w c h.1) h.1 h.2

theorem budget_H (i j : I) :
    Budget (dim I+(dim I + (dim I + (dim I+1)))) (p.EdgeTest i j) :=
  fun z w c h => (p.num_H z w i j).nz (p.budget_ok z w c h.1) h.1 h.2

end Net
end SymbolicRank

