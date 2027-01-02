import NR15.Flag.OrderedDecode
import NR15.Flag.OrderedRows
import NR15.Tier.Contact

/-! The exterior word and the actual selected principal block give
exactly the same test. All axes are enumerated without repetition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR53.Wedge NR53.Skew NR15.Root.Flag NR15.Tier.Tree Finset Submodule Module
open scoped Classical
variable {F I N H C : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [Fintype C] [DecidableEq N] [Fintype N] {A : Wedge.Form F (N → F)}
  {d : Dual F (N → F)} {o : C → H} {stem : H → N} {v : C → N → F}
  {h : I → I} {ρ : I → ℕ} {tip : C → I} {L : I → N → F}
  {a b : Choice o} {S : Finset I}

open NR15.Root
variable {x : Dual F (N → F)}

structure Atlas (o : C → H) (h : I → I) (tip : C → I)
    (stem : H → N) (v : C → N → F) (L : I → N → F)
    : Prop extends Axes o h tip where
  base : ∀ i, L (h (tip i)) = axis F (stem (o i))
  vector : ∀ i, L (tip i) = v i

namespace Atlas
variable (q : Atlas o h tip stem v L)
include q

theorem listed (l : List C) : word F L (entries h tip l) = (l.map (letter o stem v)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [entries,word,word,List.map_cons,List.prod_cons,ih,q.base,q.vector,← mul_assoc]
    rfl

theorem realization (a : Choice o) :
    ∃ l : List ↥(pins h tip a), l.Nodup ∧ (∀ i, i ∈ l) ∧
      word F (L ∘ Subtype.val) l = product (letter o stem v) a := by
  obtain ⟨l,t,r,e⟩ := q.rows a
  have g (l : List ↥(pins h tip a)) :
      word F (L ∘ Subtype.val) l = word F L (l.map Subtype.val) := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,word,word,ih]; rfl
  exact ⟨l,t,r,by rw [g,e,q.listed]; rfl⟩

omit q in
theorem read (L : I → N → F) (x : Dual F (N → F)) :
    TF.test (Wedge.extend L) x = x ∘ L := by
  funext i
  rw [← dot_axis (TF.test (Wedge.extend L) x) i,pair,extend_axis]
  rfl

theorem hit (g : DNS.Spine.Stars (A.table L) h) (n : a.val.Nonempty) :
    Hit (A.table L) (pins h tip a) (d ∘ L) (TF.test (Wedge.extend L) x) ↔
      x (responseOn A d (letter o stem v) a) ≠ 0 := by
  obtain ⟨l,t,r,e⟩ := q.realization a
  have u := A.test (L ∘ Subtype.val) d x 0 t r
  rw [e,sample,zero_mul,zero_add,← eval_first] at u
  rw [read,hit_iff (r:=0) (flat_choice g (q.valid a) ((q.nonempty a).mpr n)) g.form]
  exact u.symm

theorem wins (g : DNS.Spine.Stars (A.table L) h) (a : Choice o) :
    Won (Realizes (A.table L) h univ (d ∘ L)) (TF.test (Wedge.extend L) x) (pins h tip a) ↔
      x (responseOn A d (letter o stem v) a) ≠ 0 := by
  rw [won_iff g]
  by_cases n : a.val.Nonempty
  · rw [q.hit g n]
    exact and_iff_right ⟨subset_univ _,q.valid _,(q.nonempty _).mpr n⟩
  have e := Finset.not_nonempty_iff_eq_empty.mp n
  have z : a = choices o := Subtype.ext e
  rw [z]
  have u : ¬Live h univ (pins h tip (choices o)) :=
    fun p => n (e.symm ▸ ((q.nonempty _).mp p.2.2))
  rw [iff_false_intro u,false_and]
  simp [responseOn,NR15.Tier.Tree.test,product,choices,response]

end Atlas
end NR15.Flag.Ordered.TF
