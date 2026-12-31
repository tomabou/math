import NR53.Embed

/-! P.6. A forced edge is coded by a label and a side bit.
Selecting the same end more than once gives duplicate columns.
We handle both empty and nonempty real support. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset
variable {F I V K : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype V] [Fintype K] [DecidableEq K] {A : Matrix I I F}

def NonsingularOn (A : Matrix I I F) (S : Set I) : Prop :=
  ∀ x : I → F, (∀ i, i ∉ S → x i = 0) → (∀ i ∈ S, (A *ᵥ x) i = 0) → x = 0

theorem range_regular (A : Matrix I I F) (f : V → I) :
    Regular (A.submatrix f f) ↔ Function.Injective f ∧ NonsingularOn A (Set.range f) := by
  have pull (i : V) (x : V → F) :
      (A *ᵥ embed f x) (f i) = (A.submatrix f f *ᵥ x) i :=
    dot_embed f (A (f i)) x
  constructor
  · intro h
    have u := injective_of_regular _ h
    refine ⟨u,fun x o z => ?_⟩
    have b : embed f (x ∘ f) = x := embed_back u x
      (fun i a => o i (fun ⟨j,h⟩ => a j h.symm))
    have e : x ∘ f = 0 := h _ (funext fun i => by
      rw [← pull,b]; exact z (f i) (Set.mem_range_self i))
    rw [← b,e]
    simp [embed]
  · rintro ⟨u,h⟩ x e
    have b : embed f x = 0 := by
      apply h
      · exact fun i a => embed_out (fun j r => a ⟨j,r.symm⟩) _
      · rintro _ ⟨i,rfl⟩
        rw [pull,e]; rfl
    exact funext fun i => (embed_at u x i).symm.trans (congrFun b (f i))

abbrev Terminal (I K : Type) := I ⊕ K × Bool

def relay (K : Type) [DecidableEq K] (A : Matrix I I F) :
    Matrix (Terminal I K) (Terminal I K) F :=
  Matrix.of fun i j => match i,j with
  | .inl x, .inl y => A x y
  | .inr (k,b), .inr (l,c) => if k = l ∧ (!b) = c then (if b then -1 else 1) else 0
  | _, _ => 0

omit [DecidableEq I] in
theorem relay_real (z : Terminal I K → F) (i : I) :
    (relay K A *ᵥ z) (.inl i) = (A *ᵥ (z ∘ Sum.inl)) i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,relay]

omit [DecidableEq I] in
theorem relay_aux (z : Terminal I K → F) (k : K) (b : Bool) :
    (relay K A *ᵥ z) (.inr (k,b)) = (if b then -1 else 1) * z (.inr (k,!b)) := by
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,relay,of_apply,zero_mul,sum_const_zero,
    zero_add]
  rw [sum_eq_single (k,!b)]
  · simp
  · rintro ⟨l,c⟩ _ n
    have h : ¬(k = l ∧ (!b) = c) := fun a => n (Prod.ext a.1.symm a.2.symm)
    rw [ite_eq_right h,zero_mul]
  · simp

def Matched (S : Set (Terminal I K)) :=
  ∀ k b, Sum.inr (k,b) ∈ S → Sum.inr (k,!b) ∈ S

def visible (S : Set (Terminal I K)) := Sum.inl ⁻¹' S

theorem relay_iff (S : Set (Terminal I K)) :
    NonsingularOn (relay K A) S ↔ Matched S ∧ NonsingularOn A (visible S) := by
  constructor
  · intro h
    constructor
    · intro k b s
      by_contra x
      let i : Terminal I K := .inr (k,b)
      have n := h (axis F i) (fun j u => by
        have d : j ≠ i := fun e => u (e.symm ▸ s)
        simp [axis,d]) (by
          rintro (j|⟨l,c⟩) z
          · rw [relay_real,show axis F i ∘ Sum.inl = 0 by ext; simp [axis,i]]
            rw [mulVec_zero]; rfl
          · have e : (Sum.inr (l,!c) : Terminal I K) ≠ i := by
              intro e
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
              simp at x
              exact x z
            rw [relay_aux]; simp [axis,e])
      simpa [axis] using congrFun n i
    · intro x o z
      let y : Terminal I K → F := Sum.elim x (fun _ => 0)
      have n := h y (by
        rintro (i|j) a
        · exact o i a
        · rfl) (by
          rintro (i|⟨j,b⟩) a
          · rw [relay_real]; exact z i a
          · rw [relay_aux]; simp [y])
      exact funext fun i => congrFun n (.inl i)
  · rintro ⟨h,y⟩ x o z
    have e : x ∘ Sum.inl = 0 := y _ (fun i a => o (.inl i) a)
      (fun i a => (relay_real x i).symm.trans (z _ a))
    funext j
    rcases j with i|⟨k,b⟩
    · exact congrFun e i
    by_cases m : Sum.inr (k,b) ∈ S
    · have d := z _ (h k b m)
      rw [relay_aux] at d
      cases b <;> simpa using d
    · exact o _ m

end NR53.Skew
