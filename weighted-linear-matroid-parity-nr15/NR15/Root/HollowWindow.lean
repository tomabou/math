import NR15.Root.HollowKeep

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

variable {E : J → Finset I} {s : J → I → F}

variable {j l : J}


/-- An opened residual compartment. The extension of s j to new
replacement sockets vanishes. -/
structure Window (K : Matrix I I F) (U : Finset I)
    (E : J → Finset I) (s : J → I → F) (j : J) : Prop where
  flat : Flat K (E j)
  aside : ∀ i, i ≠ j → ∀ x y, Unseen (E j ∪ U) (s j) x → Unseen (E i) (s i) y →
    link K x y = 0

theorem Window.focus (w : Window K U E s j) (r : Rooms K Q E s u)
    (h : On Q x) (a : mark u x = 0) (m : Unseen (E j ∪ U) (s j) y) :
    link K y x = link K y (trim (E j) x) := by
  classical
  calc
    _ = link K y (∑ l, trim (E l) x) := by rw [← r.expand h a]
    _ = ∑ l, link K y (trim (E l) x) := by rw [link,mulVec_sum,dotProduct_sum]; rfl
    _ = _ := by
      rw [sum_eq_single_of_mem j (mem_univ _)]
      exact fun l _ t => w.aside _ t _ _ m ⟨trim_on _ _,r.each x h a l⟩

theorem Window.correction (w : Window K U E s j) (c : Screen K Q B S E s u v H)
    (m : Unseen U (K *ᵥ v j) x) :
    ∃ p, On (E j) p ∧ Unseen (E j ∪ U) (s j) (x-p) ∧ Silent K v (x-p) := by
  obtain ⟨k,q,b⟩ := (c.ray j).witness w.flat
  let p := ((s j ⬝ᵥ x)/(s j ⬝ᵥ k)) • k
  have a : On (E j) p := on_scale q.1 _
  have t : Unseen (E j ∪ U) (s j) (x-p) :=
    ⟨(m.1.mono subset_union_right).sub (a.mono subset_union_left),by
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ b,sub_self]⟩
  refine ⟨p,a,t,?_⟩
  intro i
  by_cases e : i = j
  · rw [e,link,sub_dotProduct,(c.ray j).rad.dot a,sub_zero,dotProduct_comm]
    exact m.2
  exact w.aside i e _ _ t ⟨(c.ray i).rad.1,(c.ray i).orth⟩

end NR15.Root.Hollow
