import NR15.WP.Patron

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}

variable {r' : ℕ → ℕ} {χ' : ℕ → Bool} {Y' B' : Columns F}

theorem reach_first (c : Classes R V A r) (g : DP.Open R V A)
    (w : Best R (Pair V A a b) P) (v : Reach R V A a b P i) (t : i ∈ V)
    (e : r i ∉ (P ∩ V).image r) : Reach R V A a b P (r i) := by
  have h (u) (hu : Reach R V A a b P u) (q : u ∈ V) (z : r u = r i) :
      Reach R V A a b P (r i) := by
    induction hu with
    | source _ _ hv => exact False.elim (hv q)
    | @next j k d h₀ hk np hv y m ih =>
      by_cases b : j ∈ cell V r k
      · exact ih (mem_cell.mp b).1 ((mem_cell.mp b).2.trans z)
      have p (l) (hl : l ∈ P) : l ∉ cell V r k := by
        intro a
        obtain ⟨v,u⟩ := mem_cell.mp a
        exact e (mem_image.mpr ⟨_,mem_inter.mpr ⟨hl,v⟩,u.trans z⟩)
      obtain ⟨f,l⟩ := c.value _ hv
      have vv : r i ∈ V := by rw [← z];exact c.mem k hv
      have pr : r i ∉ P := fun h => e (mem_image.mpr
        ⟨_,mem_inter.mpr ⟨h,vv⟩,c.fixed _ t⟩)
      refine .next h₀ (g.sub vv) pr vv y fun r₀ => m ?_
      have eq : read P d (A k) = f * read P d (A (r k)) := by
        rw [DP.read,DP.read,mul_sum]
        apply sum_congr rfl
        intro a ha
        rw [l _ (w.sub ha) (p a ha),mul_left_comm]
      unfold DP.act at r₀
      rw [DP.act,eq,l _ h₀.row.1 b,← mul_sub,z,r₀,mul_zero]
  exact h i v t rfl

def Grouped (p : Atlas R V A) (r : ℕ → ℕ) :=
  Heads V r ∧ Partition V p.key r ∧ ∀ i j, p.key i = p.key j → r i = r j

theorem exists_grouped (p : Atlas R V A) : ∃ r, Grouped p r := by
  let f (j) := if h : (p.group j).part.Nonempty then (p.group j).part.min' h else 0
  have m (i j) (e : p.key i = p.key j) : f i = f j := by simp only [f,p.same e]
  have t (i) (hi : i ∈ V) : f i ∈ (p.group i).part ∧ f i ≤ i := by
    have v : i ∈ (p.group i).part := Atlas.mem_iff.mpr ⟨hi,rfl⟩
    unfold f
    rw [dite_eq_left (show (p.group i).part.Nonempty from ⟨i,v⟩)]
    exact ⟨min'_mem ..,min'_le _ _ v⟩
  have u (i) (hi : i ∈ V) := (Atlas.mem_iff.mp (t i hi).1).2
  exact ⟨f,⟨fun i hi => (p.group i).sub (t _ hi).1,fun i hi => m _ _ (u _ hi),
    fun i hi => (t i hi).2⟩,fun i hi j hj => ⟨m i j,fun e =>
      (u _ hi).symm.trans ((congrArg p.key e).trans (u _ hj))⟩,m⟩

theorem Grouped.coarse (e : Grouped p r) (_h : Heads V s)
    (w : ∀ i ∈ V, p.key (s i) = p.key i) : Coarsens V s r := by
  intro i hi j hj z
  exact e.2.2 _ _ ((w _ hi).symm.trans ((congrArg p.key z).trans (w _ hj)))

end NR15.WP
