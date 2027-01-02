import NR15.WP.Atlas

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Atlas
variable {p q o : Atlas R V A}

structure Origin (V : Finset ℕ) (s : ℕ → ℕ) : Prop extends Heads V s where
  unmarked : ∀ j, j ∉ V → s j = j

theorem Origin.off (h : Origin V s) (hi : i ∉ V) (e : s j = s i) : j = i := by
  by_cases y : j ∈ V
  · exact False.elim (hi (by rw [← h.unmarked i hi,← e]; exact h.mem _ y))
  rwa [h.unmarked i hi,h.unmarked j y] at e

theorem initial (g : DP.Open R V A) (c : Classes R V A s) (h : Origin V s) :
    ∃ p : Atlas R V A, p.key = s ∧ ∀ i, i ∉ V → p.Fresh i := by
  have k (j : ℕ) : ∃ t : Cut V R A, t.part = DP.cell V s j ∧ (j ∉ V → t.out = 0) := by
    by_cases v : j ∈ V
    · obtain ⟨C,a,_⟩ := c.group g v
      exact ⟨C,a,fun n => False.elim (n v)⟩
    refine ⟨.single _ _ _ 0,?_,fun _ => rfl⟩
    change ∅ = DP.cell V s j
    symm
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨a,b⟩ := mem_cell.mp hi
    exact v (h.off v b ▸ a)
  choose t w l using k
  have m (i : ℕ) : s (s i) = s i := by
    by_cases v : i ∈ V
    · exact c.fixed _ v
    exact congrArg _ (h.unmarked _ v)
  let p : Atlas R V A := ⟨s,fun i => t (s i),fun i => by simp only [w,DP.cell,m],
    fun e => congrArg t e⟩
  refine ⟨p,rfl,fun i hi => ⟨fun _ e => h.off hi e,?_,?_⟩⟩
  · rw [p.part i]; apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨a,b⟩ := mem_cell.mp hj
    exact hi (h.off hi b ▸ a)
  change (t (s i)).out = 0
  rw [h.unmarked i hi]
  exact l i hi

end Atlas
end NR15.WP
