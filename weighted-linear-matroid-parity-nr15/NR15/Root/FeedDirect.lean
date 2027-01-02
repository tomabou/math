import NR15.Root.FeedPair

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

theorem Feed.only (g : Good X x) (m : i ∈ D) (o : j ∈ D) : Feed X D x i j x [] := by
  refine ⟨.refl _,g,?_,le_rfl,by simp,le_rfl,by simp [Known]⟩
  intro R V N A _ _ s h t
  refine ⟨fun q => by contradiction,fun _ => ⟨?_,t,h⟩⟩
  by_cases q : i ∈ keep D A
  · rintro ⟨P,u,p⟩
    apply ((pair_sub (A j 1 / A i 1)).mpr p).swap.nonzero
    intro l v
    by_cases w : l = 1
    · subst l
      simp [div_mul_cancel₀ _ (mem_filter.mp q).2]
    simp [s _ o _ (u v) w,s _ m _ (u v) w]
  exact inactive h.board m q (s i m)

theorem Feed.removed (g : Good X x) (m : i ∈ D) (q : i ∉ x.live) :
    Feed X D x i j x [] := by
  refine ⟨.refl _,g,?_,le_rfl,by simp,le_rfl,by simp [Known]⟩
  intro R V N A _ _ s h t
  exact ⟨fun q => by contradiction,fun _ =>
    ⟨inactive h.board m (fun e => q (mem_filter.mp (t ▸ e)).1) (s _ m),t,h⟩⟩

def fired (F : Type) [Field F] (i : ℕ) (P : Finset ℕ) : Log F := [(direct F i,shell P)]

theorem Feed.direct (g : Good X x) (m : i ∈ D) (q : i ∈ x.live)
    (o : j ∈ x.named) (c : Chain X x.cols (x.cols j) P) :
    Feed X D x i j (x.shrink (x.live.erase i)) (fired F i P) := by
  have u := erase_subset i x.live
  have e := shrink_ext (x:=x) u
  refine ⟨e,g.shrink u,?_,?_,?_,?_,?_⟩
  · intro R V N A t a s h b
    have z := e.fits a
    have v := chain_cast c (z.copy g)
      ((z.agree g o).restrict (show X ⊆ Symbol.normal X ∪ x.live from
        fun _ m => mem_union_left _ (mem_insert_of_mem m)))
    constructor
    · intro T p
      simp only [fired,award_step,val_direct,award_none] at p
      split at p
      · contradiction
      next d =>
        obtain rfl := Option.some.inj p
        exact h.board.dedicated (h.visible _ (t o)) (mem_filter.mpr ⟨m,d⟩) v
    intro p
    have d : A i 1 = 0 := by
      by_contra w; simp [fired,award,w] at p
    refine ⟨inactive h.board m (by simp [keep,d]) (s _ m),?_,h⟩
    rw [b]
    ext l
    simp only [shrink,keep,mem_filter,mem_erase]
    grind
  · change x.lead.card + (x.live.erase i).card + 1 ≤ x.lead.card + x.live.card
    have t := card_erase_add_one q
    omega
  · change x.lead.card + (x.free - x.free) ≤ x.lead.card
    simp
  · simp [fired,charged,Symbol.direct]
    exact le_rfl
  simp [Known,fired,Symbol.direct]

theorem Induction.feed {E : Property F} (w₀ : Induction X E) (g : Good X x)
    (m : i ∈ x.named ∪ D) (v : j ∈ x.named ∪ D) : ∃ y L, Feed X D x i j y L := by
  have f (a b) (l : a ∈ D) (r : b ∈ x.named) : ∃ y L, Feed X D x a b y L := by
    by_cases t : a ∈ x.live
    · obtain ⟨_,c⟩ := g.chain (x.cols b)
      exact ⟨_,_,.direct g l t r c⟩
    exact ⟨_,_,.removed g l t⟩
  rcases mem_union.mp m with h|h <;> rcases mem_union.mp v with t|t
  · by_cases e : x.link i = x.link j
    · exact ⟨_,_,.same g h t e⟩
    obtain ⟨_,_,p,_⟩ := w₀.any g h t e
    exact ⟨_,_,.call g h t p⟩
  · obtain ⟨_,_,p⟩ := f _ _ t h; exact ⟨_,_,p.swap⟩
  · exact f _ _ h t
  exact ⟨_,_,.only g h t⟩

end Sheet
end Symbol
end NR15.Root.Flag
