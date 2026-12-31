import NR53.Pieces

/-! Partition into individually valid exchanges of paired selections.
Common pairs and common singletons receive a single label in both bases. -/
set_option autoImplicit false
namespace NR53
open Finset Module Blocks
variable {F : Type} [Field F] {p r : ℕ}
  {J K : Selection p} {S T : Selection r}

abbrev Palette (J : Selection p) (S : Selection r) := Label (Ax (LocalAxes J S))

def layout (J K : Selection p) (S T : Selection r) :
    ((↥J ⊕ ↥K) × Bool) ⊕ (↥S ⊕ ↥T) ≃ LocalAxes J S ⊕ LocalAxes K T :=
  ((Equiv.sumProdDistrib _ _ _).sumCongr (Equiv.refl _)).trans
    (Equiv.sumSumSumComm _ _ _ _)

section Merge
variable {I L : Type} [DecidableEq I] [Inhabited L] {s t : Finset I}

/-- Merge functions on subtypes into a total function on column IDs.
The default plays no role outside the union. -/
def merge (a : ↥s → L) (b : ↥t → L) (i : I) : L :=
  if hi : i ∈ s then a ⟨i,hi⟩ else if hj : i ∈ t then b ⟨i,hj⟩ else default

theorem merge_left (a : ↥s → L) (b : ↥t → L) (i : ↥s) :
    merge a b i.val = a i := by simp [merge,i.property]

theorem merge_right {a : ↥s → L} {b : ↥t → L}
    (eq : ∀ i j, (i : ↥s).val = (j : ↥t).val → a i = b j) (j : ↥t) :
    merge a b j.val = b j := by
  unfold merge
  split
  · exact eq _ _ rfl
  · rw [dite_eq_left j.property]

end Merge

abbrev Ground (r p : ℕ) := (Fin p × Bool) ⊕ Fin r

noncomputable def ground (A : Mat F r p) : Ground r p → Fin r → F :=
  Sum.elim A.col (Pi.basisFun F (Fin r))

def ids (J : Selection p) (S : Selection r) : LocalAxes J S → Ground r p :=
  Sum.map (fun j => (j.1.val,j.2)) Subtype.val

theorem ids_injective : Function.Injective (ids J S) := by
  rintro (⟨i,b⟩|i) (⟨j,d⟩|j) h <;> simp [ids] at h ⊢ <;> exact h

theorem ground_ids (A : Mat F r p) (J : Selection p) (S : Selection r) :
    augmented A J S = ground A ∘ ids J S := by
  funext i
  cases i <;> rfl

variable {L : Type} [DecidableEq L]

theorem splice_independent (A : Mat F r p)
    (a : LocalAxes J S ⊕ LocalAxes K T → L)
    (c : Fin p → L) (d : Fin r → L)
    (h₁ : ∀ (i : ↥J) b, a (Sum.inl (Sum.inl (i,b))) = c i.val)
    (h₂ : ∀ (i : ↥K) b, a (Sum.inr (Sum.inl (i,b))) = c i.val)
    (h₃ : ∀ i : ↥S, a (Sum.inl (Sum.inr i)) = d i.val)
    (h₄ : ∀ i : ↥T, a (Sum.inr (Sum.inr i)) = d i.val)
    (k : L) (hi : LinearIndepOn F (Sum.elim (augmented A J S) (augmented A K T))
      (side a k)) :
    LinearIndependent F (augmented A (swapPart c k J K) (swapPart d k S T)) := by
  let f : ↥(side a k) → Ground r p := fun z => Sum.elim (ids J S) (ids K T) z.val
  have hli : LinearIndependent F (ground A ∘ f) := by
    change LinearIndependent F (fun z : ↥(side a k) =>
      Sum.elim (augmented A J S) (augmented A K T) z.val) at hi
    convert hi using 1
    funext z
    rcases z with ⟨(i|i),h⟩ <;> simp only [Function.comp_apply,f,ground_ids,
      Sum.elim_inl,Sum.elim_inr]
  rw [ground_ids]
  apply by_range hli ids_injective
  rintro _ ⟨(⟨i,b⟩|i),rfl⟩
  · rcases mem_swapPart.mp i.property with ⟨h,ne⟩|⟨h,eq⟩
    · have hn := (h₁ ⟨i.val,h⟩ b).trans_ne ne
      exact ⟨⟨Sum.inl (Sum.inl (⟨i.val,h⟩,b)),hn⟩,rfl⟩
    · have he := (h₂ ⟨i.val,h⟩ b).trans eq
      exact ⟨⟨Sum.inr (Sum.inl (⟨i.val,h⟩,b)),he⟩,rfl⟩
  · rcases mem_swapPart.mp i.property with ⟨h,ne⟩|⟨h,eq⟩
    · have hn := (h₃ ⟨i.val,h⟩).trans_ne ne
      exact ⟨⟨Sum.inl (Sum.inr ⟨i.val,h⟩),hn⟩,rfl⟩
    · have he := (h₄ ⟨i.val,h⟩).trans eq
      exact ⟨⟨Sum.inr (Sum.inr ⟨i.val,h⟩),he⟩,rfl⟩

theorem splices_complete [Fintype L] (A : Mat F r p)
    (x : Completed A J S) (y : Completed A K T)
    (c : Fin p → L) (d : Fin r → L)
    (h : ∀ k, LinearIndependent F (augmented A (swapPart c k J K) (swapPart d k S T))) :
    ∀ k, Completed A (swapPart c k J K) (swapPart d k S T) := by
  let sz := fun k => 2*(swapPart c k J K).card + (swapPart d k S T).card
  have le : ∀ k, sz k ≤ r := fun k => local_columns_le (h k)
  have eq : ∀ k, sz k + (2*(piece c k J).card + (piece d k S).card) =
      r + (2*(piece c k K).card + (piece d k T).card) := by
    intro k
    have := card_swap c k J K
    have := card_swap d k S T
    have := x.2
    unfold sz
    omega
  have total := sum_congr (s₁ := univ) rfl (fun k _ => eq k)
  simp only [sum_add_distrib,← mul_sum,sum_piece_card,x.2,y.2] at total
  exact fun k => ⟨h k,saturated le (Nat.add_right_cancel total) k⟩

theorem count_pieces {I : Type} [DecidableEq I] (s : Finset I) (d : I → L) (k : L) :
    (fiber (fun i : ↥s => d i.val) k).card = (piece d k s).card := by
  simp only [piece,fiber,card_filter]
  exact (sum_subtype s (fun _ => Iff.rfl) (fun i => if d i = k then (1:ℕ) else 0)).symm

/-- A single coloring controls all exchanges against the two fixed endpoints. -/
structure Partition (A : Mat F r p) (J K : Selection p) (S T : Selection r)
    (L : Type) [DecidableEq L] where
  pair : Fin p → L
  unit : Fin r → L
  width : ∀ k, (piece unit k S).card + (piece unit k T).card ≤ 2
  step : ∀ k, Completed A (swapPart pair k J K) (swapPart unit k S T)

theorem partition_exists {A : Mat F r p} (x : Completed A J S) (y : Completed A K T) :
    Nonempty (Partition A J K S T (Palette J S)) := by
  classical
  have hx : Fintype.card (LocalAxes J S) = finrank F (Fin r → F) := by
    rw [local_axes_card,x.2,finrank_pi,Fintype.card_fin]
  have hy : Fintype.card (LocalAxes K T) = Fintype.card (LocalAxes J S) := by
    rw [local_axes_card,local_axes_card,x.2,y.2]
  obtain ⟨a,hp,hs,hl⟩ := two_bases x.1 y.1 hx hy (layout J K S T)
  let c₁ (i : ↥J) := a (Sum.inl (Sum.inl (i,false)))
  let c₂ (i : ↥K) := a (Sum.inr (Sum.inl (i,false)))
  let d₁ (i : ↥S) := a (Sum.inl (Sum.inr i))
  let d₂ (i : ↥T) := a (Sum.inr (Sum.inr i))
  let c := merge c₁ c₂
  let d := merge d₁ d₂
  have cp : ∀ i j, (i : ↥J).val = (j : ↥K).val → c₁ i = c₂ j := by
    intro i j e
    apply common_color hl (i := Sum.inl (i,false)) (j := Sum.inl (j,false))
    change A.col (i.val,false) = A.col (j.val,false)
    rw [e]
  have dp : ∀ i j, (i : ↥S).val = (j : ↥T).val → d₁ i = d₂ j := by
    intro i j e
    apply common_color hl (i := Sum.inr i) (j := Sum.inr j)
    exact congrArg (Pi.basisFun F (Fin r)) e
  have h₁ (i : ↥J) (b : Bool) : a (Sum.inl (Sum.inl (i,b))) = c i.val := by
    rw [show c i.val = c₁ i from merge_left _ _ _]
    cases b
    · rfl
    · exact (hp (Sum.inl i)).symm
  have h₂ (i : ↥K) (b : Bool) : a (Sum.inr (Sum.inl (i,b))) = c i.val := by
    rw [show c i.val = c₂ i from merge_right cp i]
    cases b
    · rfl
    · exact (hp (Sum.inr i)).symm
  have h₃ (i : ↥S) : a (Sum.inl (Sum.inr i)) = d i.val := (merge_left d₁ d₂ i).symm
  have h₄ (i : ↥T) : a (Sum.inr (Sum.inr i)) = d i.val := (merge_right dp i).symm
  refine ⟨⟨c,d,fun k => ?_,splices_complete A x y c d
    (fun k => splice_independent A a c d h₁ h₂ h₃ h₄ k (hl k))⟩⟩
  rw [← count_pieces,← count_pieces]
  apply le_trans _ (hs k)
  simp only [fiber,card_filter,Fintype.sum_sum_type]
  apply le_of_eq
  exact congrArg₂ Nat.add
    (sum_congr rfl (fun i _ => by rw [← h₃ i]; rfl))
    (sum_congr rfl (fun i _ => by rw [← h₄ i]; rfl))

end NR53
