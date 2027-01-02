import NR15.Flag.OrderedBuild

/-! Homogeneity of the trial response. A monochromatic vector
is a one-generator word of a single grade in the old two-part
exposure calculus. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}
open Pf.Tag.Setting NR53.Wedge.Recover NR15.Root.Tags
variable {s : N → ℤ} {r t u : ℤ} {Y : Channel F N} {a : Choice o}

def solid (s : N → ℤ) (u : ℤ) (x : N → F) :=
  ∀ i, x i ≠ 0 → s i = u
def mono (s : N → ℤ) (x : N → F) := ∃ u, solid s u x

theorem solid.expose (e : solid s u x) : Exposure 0 s 0 u (gen F x) (gen F x) :=
  Exposure.vector (fun i h => ⟨le_rfl,e i h⟩) (fun _ => by simp)

theorem exposed (e : ∀ i, mono s (v i)) (a : Choice o) :
    ∃ r, Exposure 0 s 0 r (used stem v a) (used stem v a) := by
  have aux (l : List C) : ∃ r,
      Exposure 0 s 0 r (l.map (letter o stem v)).prod (l.map (letter o stem v)).prod := by
    induction l with
    | nil => exact ⟨_,.nil⟩
    | cons i l ih =>
      obtain ⟨r,q⟩ := ih
      obtain ⟨b,p⟩ := e i
      rw [List.map_cons,List.prod_cons]
      exact ⟨_,(((Exposure.atom 0 s (stem (o i))).product p.expose).product q).change
        (by simp) rfl⟩
  exact aux a.val.toList

theorem response_grade (q : Exposure 0 s 0 r Y Y)
    (p : Wedge.Priced 0 s 0 t start start)
    (c : Compatible 0 s A A) :
    solid s (t+r) (test A start Y) := by
  intro i h
  have v := (((q.contract c).cut_pair p).cut_pair (priced_coord 0 s i)).read_zero h
  exact neg_add_eq_zero.mp v.2

theorem grade (e : ∀ i, mono s (v i)) (a : Choice o)
    (p : Wedge.Priced 0 s 0 t start start)
    (c : Compatible 0 s A A) :
    mono s (responseOn A start (letter o stem v) a) := by
  obtain ⟨_,q⟩ := exposed (stem:=stem) e a
  exact ⟨_,response_grade q p c⟩

theorem heavy_grade (e : ∀ i, mono s (v i)) (a : Choice o)
    (f : mono s x) (p : Wedge.Priced 0 s 0 t start start)
    (c : Compatible 0 s A A) :
    mono s (Heavy.update A start hub (used stem v a) x) := by
  obtain ⟨_,q⟩ := exposed (stem:=stem) e a
  obtain ⟨_,w⟩ := f
  have h := ((Exposure.atom 0 s hub).product w.expose).product q
  simp only [Heavy.update,LinearMap.comp_apply,LinearMap.mulRight_apply,spoke,LinearMap.mulLeft_apply]
  exact ⟨_,response_grade (h.change (by simp) rfl) p c⟩

theorem solid.through {L : (N → F) →ₗ[F] (N → F)}
    (q : solid s u x) (e : ∀ i, solid s (s i) (L (axis F i))) :
    solid s u (L x) := by
  intro i h
  have m : x = ∑ j, x j • axis F j := by
    ext j
    exact (embed_at (f := id) Function.injective_id x j).symm
  rw [m,map_sum,Finset.sum_apply] at h
  obtain ⟨j,_,z⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at z
  exact (e j i (right_ne_zero_of_mul z)).trans (q _ (left_ne_zero_of_mul z))

end NR15.Flag.Ordered
