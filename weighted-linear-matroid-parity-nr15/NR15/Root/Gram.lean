import NR15.Root.Contraction
import NR15.Root.Packets

/-! A contraction of a root selection is exactly the regularity
test on its real coordinates. The chosen word has the singletons
first, followed by the slot factors in the order of evaluation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Gram
open NR53 NR53.Wedge NR53.Skew Matrix Finset Binary Tags
variable {F I J K M : Type} [Field F] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] {Z : Finset I} {X : Finset J}
  {v : J → Channel F I} {A : Form F (I → F)}
  {pairs : J → Bool → K} {unit : I → K} {x : K → I → F}

theorem word_map {V : Type} [AddCommGroup V] [Module F V] (f : M → K) (w : K → V)
    (l : List M) : word F w (l.map f) = word F (w ∘ f) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,word,word,ih]; rfl

theorem unit_word (Z : Finset I) (F : Type) [Field F] :
    ∃ l : List ↥Z, l.Nodup ∧ (∀ i, i ∈ l) ∧
      fixedAxes F Z = word F (axis F ∘ Subtype.val) l := by
  obtain ⟨l,e⟩ := list_lift (T := Z) Z.toList fun i h => mem_toList.mp h
  have d := nodup_toList Z
  rw [← e] at d
  refine ⟨l,d.of_map,?_,by rw [fixedAxes,← e,word_map]⟩
  intro i
  obtain ⟨j,h,r⟩ := List.mem_map.mp (e.symm ▸ mem_toList.mpr i.property :
    i.val ∈ l.map Subtype.val)
  exact (Subtype.ext r : j = i) ▸ h

theorem pair_word (x : K → I → F) (pairs : J → Bool → K)
    (off : ∀ j, j ∉ X → v j = 1)
    (on : ∀ j ∈ X, v j = gen F (x (pairs j false)) * gen F (x (pairs j true))) :
    ∃ l : List ↥X, l.Nodup ∧ (∀ i, i ∈ l) ∧ (univ.toList.map v).prod =
      word F (fun i : ↥X × Bool => x (pairs i.1.val i.2)) (doubleList l) := by
  let js := univ.toList.filter (fun i => i ∈ X)
  have eq (i : J) : i ∈ js ↔ i ∈ X := by simp [js]
  have prod (l : List J) : (l.map v).prod = ((l.filter (fun i => i ∈ X)).map v).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases h : i ∈ X
      · simp [h,ih]
      · simp [h,off i h,ih]
  obtain ⟨l,e⟩ := list_lift (T := X) js (fun i => (eq i).mp)
  have d : js.Nodup := (nodup_toList _).filter _
  rw [← e] at d
  refine ⟨l,d.of_map,?_,?_⟩
  · intro i
    obtain ⟨j,h,r⟩ := List.mem_map.mp (e.symm ▸ (eq i).mpr i.property :
      i.val ∈ l.map Subtype.val)
    exact (Subtype.ext r : j = i) ▸ h
  rw [prod]
  change (js.map v).prod = _
  rw [← e]
  clear d e
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,doubleList,word,word,ih,on i.val i.property,
      mul_assoc]

theorem regular (c : Function.Injective (axisOf pairs unit X Z))
    (singles : ∀ i ∈ Z, x (unit i) = axis F i)
    (off : ∀ j, j ∉ X → v j = 1)
    (on : ∀ j ∈ X, v j = gen F (x (pairs j false)) * gen F (x (pairs j true))) :
    contract (testAxes A Z) v ≠ 0 ↔
      Schur.Nonsingular (A.table x) (packet pairs unit X Z) := by
  let f := axisOf pairs unit X Z
  obtain ⟨a,na,ca,ea⟩ := unit_word Z F
  obtain ⟨b,nb,cb,eb⟩ := pair_word x pairs off on
  let l : List (Labels X Z) := a.map Sum.inr ++ (doubleList b).map Sum.inl
  have n : l.Nodup := by
    rw [List.nodup_append]
    exact ⟨na.map Sum.inr_injective,(nodup_double nb).map Sum.inl_injective,by simp⟩
  have h (i : Labels X Z) : i ∈ l := by
    rcases i with ⟨j,d⟩|k
    · simp [l,mem_double,cb]
    · simp [l,ca]
  have s : (x ∘ f) ∘ Sum.inr = axis F ∘ (Subtype.val : ↥Z → I) := by
    funext i
    exact singles _ i.property
  have w : fixedAxes F Z * (univ.toList.map v).prod = word F (x ∘ f) l := by
    rw [ea,eb,word_append,word_map,word_map,s]
    rfl
  have e : Set.range f = (packet pairs unit X Z : Set K) := by
    ext i; simp [f,Binary.packet]
  change vac (A.C (fixedAxes F Z * (univ.toList.map v).prod)) ≠ 0 ↔ _
  rw [w,Form.paired _ _ n h]
  change Regular ((A.table x).submatrix f f) ↔ _
  rw [range_regular,e,and_iff_right c]
  rfl

end NR15.Root.Gram
