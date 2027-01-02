import NR15.Tier.StudyEntry
import NR15.Chart.Cell

/-! A quotient chart is uniquely determined by alternating signs,
bipartiteness and the actual columns modulo the private columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew Chart Matrix Finset Classical Module
variable {F : Type} [Field F] {r p h : ℕ}
  {Y : Mat F (r+h+h) (p+h)} {J : Selection p} {C B : Chart.Form F p}

def withExtra (J : Selection p) (h : ℕ) := Extra.encode J (univ : Selection h)
def SameSide (J : Selection p) (B : Chart.Form F p) :=
  ∀ i k, (i.1 ∈ J ↔ k.1 ∈ J) → B i k = 0

theorem read_axis (v : CompletePairs Y (withExtra J h))
    (i : Axis p) (m : i.1 ∈ J) :
    ∃ L : (Fin (r+h+h) → F) →ₗ[F] F, aux Y ≤ LinearMap.ker L ∧
      ∀ x : Axis p → F, (∀ j, j.1 ∉ J → x j = 0) → L (inside Y x) = x i := by
  let K := withExtra J h
  let b := Basis.mk (free_iff.mp v.1) ((space_top.mp v).1.ge)
  have t : Fin.castAdd h i.1 ∈ K := (Extra.mem_first _ _ _).mpr m
  let e : ↥K × Bool := (⟨_,t⟩,i.2)
  let L := b.coord e
  have l : ∀ k : ↥K × Bool, L ((selected Y K).col k) = if k = e then 1 else 0 := by
    intro k
    change b.coord e ((selected Y K).col k) = _
    have u (j) : b j = (selected Y K).col j := Basis.mk_apply _ _ _
    rw [← u,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  refine ⟨L,?_,?_⟩
  · rw [aux,space_extra]
    refine ⟨fun _ b => (notMem_empty _ b).elim,?_⟩
    intro j _
    rw [NR53.plane,Submodule.span_le]
    rintro _ ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    let a : ↥K × Bool := (⟨_,(Extra.mem_last _ _ _).mpr (mem_univ j)⟩,w)
    have n : a ≠ e := by
      intro q
      have := congrArg (fun k : ↥K × Bool => k.1.val.val) q
      change p+j.val = i.1.val at this
      omega
    exact (l a).trans (ite_eq_right n)
  intro x q
  rw [inside,map_sum,sum_eq_single i]
  · rw [map_smul,show L (Y.col (up h i)) = 1 from (l e).trans (ite_eq_left rfl),
      smul_eq_mul,mul_one]
  · intro k _ n
    by_cases y : k.1 ∈ J
    · let a : ↥K × Bool := (⟨_,(Extra.mem_first _ _ _).mpr y⟩,k.2)
      have z : a ≠ e := by
        intro g
        apply n
        have u := congrArg (fun k : ↥K × Bool => k.1.val.val) g
        exact Prod.ext (Fin.ext u) (congrArg (fun l : ↥K × Bool => l.2) g)
      rw [map_smul,show L (Y.col (up h k)) = 0 from (l a).trans (ite_eq_right z),smul_zero]
    rw [q k y,zero_smul,map_zero]
  exact fun g => (g (mem_univ i)).elim

theorem unique (v : CompletePairs Y (withExtra J h))
    (s : Chart.Quotient Y J C) (b : Chart.Quotient Y J B)
    (t : SameSide J C) (q : SameSide J B) (a : Alt C) (g : Alt B) : C = B := by
  have e (i k : Axis p) (m : i.1 ∈ J) : C i k = B i k := by
    let x := axis F k
    obtain ⟨L,y,h⟩ := read_axis v i m
    let u := coeff J x (C *ᵥ x)
    let z := coeff J x (B *ᵥ x)
    have r : inside Y (u - z) = inside Y u - inside Y z := by
      simp [inside,sub_smul,sum_sub_distrib]
    have d := h (u-z) (fun j w => by simp [u,z,coeff,w])
    rw [r,map_sub,LinearMap.mem_ker.mp (y (s x)),LinearMap.mem_ker.mp (y (b x))] at d
    rw [Pi.sub_apply,sub_zero] at d
    have w := sub_eq_zero.mp d.symm
    simpa [u,z,coeff,m,x,mulVec] using w
  ext i k
  by_cases m : i.1 ∈ J
  · exact e i k m
  by_cases n : k.1 ∈ J
  · rw [a.entry i k,g.entry i k,e k i n]
  rw [t _ _ (iff_of_false m n),q _ _ (iff_of_false m n)]

end NR15.Tier.Study
