import NR15.WP.Funds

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

variable {U₀ : Caps} {r' : ℕ → ℕ} {χ' : ℕ → Bool} {Y' B' : Columns F}

theorem wallet_patron (e : Grouped p r) (h : Heads V s)
    (w : ∀ i ∈ V, p.key (s i) = p.key i) : Patron p s χ (wallet V S s r χ U₀) := by
  refine ⟨h,w,?_,?_⟩
  · intro i ih j jv t l
    have a := e.2.2 i j t
    exact wallet_old ih (.inl fun g => l.not_ge (g ▸ a.symm ▸ e.1.low _ jv))
  intro i ih b n j jh y x
  by_contra z
  apply n
  rw [← b]
  apply wallet_old ih
  by_cases f : r i = i
  · exact .inr (.inr (.inr ⟨_,mem_band.mpr ⟨jh,fun _ => y⟩,z,(e.2.2 _ _ x).trans f⟩))
  exact .inl f

theorem wallet_white (e : Grouped p r) (v : i ∈ U₀ false) :
    White p s χ (wallet V S s r χ U₀) i := by
  intro j hj z w
  rw [← w]
  apply wallet_old hj
  by_cases b : r j = j
  · exact .inr (.inr (.inl (mem_image.mpr ⟨i,by rw [w];exact v,
        (e.2.2 _ _ z.symm).trans b⟩)))
  exact .inl b

theorem wallet_full (e : Grouped p r) (v : i ∈ U₀ false) (u : i ∈ U₀ true) :
    Full p s χ (wallet V S s r χ U₀) i := by
  intro j hj z
  apply wallet_old hj
  by_cases b : r j = j
  · exact .inr (.inr (.inl (mem_image.mpr ⟨i,by cases χ j;exact v;exact u,
        (e.2.2 _ _ z.symm).trans b⟩)))
  exact .inl b

theorem wallet_award (w : Best R (Pair V A a b) P) :
    Award R V A s χ (wallet V (living R V A a b P) s r χ U₀) k a b := by
  intro Q v j hj _ t
  rw [v.unique w] at t
  exact wallet_old hj (.inr (.inl fun x => t ((mem_living.mp x).wake s)))

theorem retain (v : Reach R V A a b P i) (h : i ∈ V)
    (c : Classes R V A r) (g : DP.Open R V A)
    (w : Best R (Pair V A a b) P)
    (e : Bipartite R V A γ χ) (sr : S ⊆ R)
    (l : Heads (V ∩ S) r') (m : Coarsens (V ∩ S) r r') (o : DP.Open S (V ∩ S) B')
    (d : ∀ i ∈ V ∩ S, i ∉ E → χ' i = χ i ∧ ∀ j ∈ S, B' i j = DP.act P j (Y' j) (A i))
    (u : i ∈ band (leaders (V ∩ S) r') χ' β) :
    r i ∈ band (leaders V r) χ β ∩ living R V A a b P ∪ (P ∩ V ∪ E).image r := by
  by_cases f : r i ∈ (P ∩ V ∪ E).image r
  · exact mem_union_right _ f
  have y : r i ∉ (P ∩ V).image r :=
    fun t => f (image_mono r (show P ∩ V ⊆ P ∩ V ∪ E from subset_union_left) t)
  apply mem_union_left
  apply mem_inter.mpr
  refine ⟨?_,mem_living.mpr (reach_first c g w v h y)⟩
  cases β
  · exact c.toHeads.self_mem h
  exact (mem_union.mp (c.survivor g e w.sub sr l m o d u)).resolve_right f

end NR15.WP
