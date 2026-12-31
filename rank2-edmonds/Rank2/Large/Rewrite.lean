import Rank2.Large.Order
import Rank2.Large.Stretch

/-! Direct sparse overwrites. A reference to a matrix is changed
by copying and replacing one row handle and one entry handle. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Rewrite
open Matrix Code Run
variable {E I K : Type} [Field K] [DecidableEq K] [DecidableEq E] [Fintype E] [Online.Address E] [Fintype I] [Online.Address I]
  {g : Gauge K}

abbrev Input (E I : Type) := Both (Mat E E) (Mat I I)

def one (f : I → E) (t : I × I) : Code (Input E I) (Input E I) :=
  .pair (.write .fst (.addr (f t.1))
    (.write (.atIdx .fst (f t.1)) (.addr (f t.2)) (get .snd t.1 t.2))) .snd

def put (f : I → E) (t : I × I) (P : Matrix E E K) (Q : Matrix I I K) :=
  Matrix.of (Function.update (fun i => P i) (f t.1)
    (Function.update (P (f t.1)) (f t.2) (Q t.1 t.2)))

omit [Online.Address E] [Online.Address I] in
theorem one_ok (g : Gauge K) (f : I → E) (t : I × I) (P : Matrix E E K)
    (Q : Matrix I I K) :
    Meets ((one f t).run (height g) (P,Q)) (put f t P Q,Q) 10 0 :=
  ⟨rfl,le_rfl,le_rfl⟩

def sweep (f : I → E) : List (I × I) → Code (Input E I) (Mat E E)
  | [] => .fst
  | t :: l => .seq (one f t) (sweep f l)

def result (f : I → E) (P : Matrix E E K) (Q : Matrix I I K) (l : List (I × I)) :=
  l.foldl (fun P t => put f t P Q) P

omit [Online.Address E] [Online.Address I] in
theorem sweep_ok (g : Gauge K) (f : I → E) (P : Matrix E E K) (Q : Matrix I I K)
    (l : List (I × I)) :
    Meets ((sweep f l).run (height g) (P,Q)) (result f P Q l) (l.length * 10) 0 := by
  induction l generalizing P with
  | nil => exact ⟨rfl,le_rfl,le_rfl⟩
  | cons t l ih =>
    rw [sweep]
    exact (seq_meets (one_ok g f t P Q) (ih (put f t P Q))).weaken
      (by simp only [List.length_cons]; omega) le_rfl

omit [Fintype I] [Fintype E] [Field K] [DecidableEq K] [Online.Address E] [Online.Address I] in
theorem untouched (f : I → E) (P : Matrix E E K) (Q : Matrix I I K)
    (l : List (I × I)) (i j : E) (h : ∀ t ∈ l, ¬(f t.1 = i ∧ f t.2 = j)) :
    result f P Q l i j = P i j := by
  induction l generalizing P with
  | nil => rfl
  | cons t l ih =>
    have hu := h t (List.mem_cons_self ..)
    change result f (put f t P Q) Q l i j = _
    rw [ih _ (fun _ ha => h _ (List.mem_cons_of_mem _ ha))]
    by_cases hi : i = f t.1
    · exact by simp [put,hi,Function.update_of_ne (show j ≠ f t.2 from
        fun he => hu ⟨hi.symm,he.symm⟩)]
    · simp [put,hi]

omit [Fintype I] [Fintype E] [Field K] [DecidableEq K] [Online.Address E] [Online.Address I] in
theorem written {f : I → E} (hf : Function.Injective f) (P : Matrix E E K)
    (Q : Matrix I I K) (l : List (I × I)) (i j : I) (h : (i,j) ∈ l) :
    result f P Q l (f i) (f j) = Q i j := by
  induction l generalizing P with
  | nil => contradiction
  | cons t l ih =>
    change result f (put f t P Q) Q l (f i) (f j) = _
    by_cases hc : (i,j) ∈ l
    · exact ih _ hc
    rw [untouched]
    · have ht := (List.mem_cons.mp h).resolve_right hc
      subst t
      simp [put]
    · rintro ⟨u,v⟩ hv ⟨hu,hw⟩
      obtain rfl : u = i := hf hu
      obtain rfl : v = j := hf hw
      exact hc hv

def panel (f : I → E) : Code (Input E I) (Mat E E) := sweep f (Online.ordered Finset.univ)

def cost (n : ℕ) := n*n*10

omit [Online.Address E] in
theorem panel_ok (g : Gauge K) (f : I → E) (hf : Function.Injective f) (P : Matrix E E K)
    (Q : Matrix I I K) {A : Matrix E E K}
    (h₁ : ∀ i j, A (f i) (f j) = Q i j)
    (h₂ : ∀ i j, (∀ t u, ¬(f t = i ∧ f u = j)) → A i j = P i j) :
    Meets ((panel f).run (height g) (P,Q)) A (cost (Fintype.card I)) 0 := by
  have he : A = result f P Q (Online.ordered Finset.univ) := by
    ext i j
    by_cases h : ∃ t u, f t = i ∧ f u = j
    · obtain ⟨t,u,rfl,rfl⟩ := h
      rw [h₁,written hf _ _ _ _ _ (by simp)]
    · rw [untouched _ _ _ _ _ _ (fun t _ hh => h ⟨_,_,hh⟩),
        h₂ _ _ (fun _ _ hh => h ⟨_,_,hh⟩)]
  rw [he]
  simpa only [Online.length_ordered,Finset.card_univ,Fintype.card_prod,panel,cost] using
    sweep_ok g f P Q (Online.ordered Finset.univ)

end Rank2.Large.Rewrite
