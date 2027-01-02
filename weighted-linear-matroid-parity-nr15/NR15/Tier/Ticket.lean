import NR15.Tier.Terminal

/-! Identifying the odd labels with simultaneous choices of one
candidate per star. The retained original pairs have zero price. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Ordinary Finset Sum
open scoped Classical
variable {F W : Type} [Field F] {x : Input F} {leg : Y x → B x ⊕ W}

abbrev Ticket (x : Input F) := Finset (Fin (count x))

def picks (T : Labels x) : Ticket x := univ.filter fun j => candidatePair x j ∈ T

def Compatible (leg : Y x → B x ⊕ W) (A : Ticket x) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, ∀ b d : Bool, leg (i,b) = leg (j,d) → i = j ∧ b = d

def names (leg : Y x → B x ⊕ W) (A : Ticket x) : Set (B x ⊕ W) :=
  {k | ∃ i ∈ A, ∃ b, leg (i,b) = k}

def ticket (leg : Y x → B x ⊕ W) (A : Ticket x) : Labels x :=
  ((univ.filter (fun i => inl i ∉ names leg A)).image (initialPair x)) ∪
    A.image (candidatePair x)

theorem distinct_pairs (x : Input F) (i : B x) (j : Fin (count x)) :
    initialPair x i ≠ candidatePair x j := by
  intro eq
  have h : i.val = black x + j.val := congrArg Fin.val eq
  omega

theorem initial_inj (x : Input F) : Function.Injective (initialPair x) :=
  fun _ _ e => Fin.ext (congrArg (fun i : P x => i.val) e)

theorem candidate_inj (x : Input F) : Function.Injective (candidatePair x) :=
  fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e : black x+_ = _))

@[simp] theorem mem_picks (T : Labels x) (i : Fin (count x)) :
    i ∈ picks T ↔ candidatePair x i ∈ T := by simp [picks]

theorem picks_ticket (leg : Y x → B x ⊕ W) (A : Ticket x) :
    picks (ticket leg A) = A := by
  ext i
  simp [ticket,distinct_pairs,(candidate_inj x).eq_iff]

theorem old_ticket (leg : Y x → B x ⊕ W) (A : Ticket x) (i : B x) :
    i ∈ oldSet (ticket leg A) ↔ inl i ∉ names leg A := by
  change initialPair x i ∈ ticket leg A ↔ _
  have q (j) : candidatePair x j ≠ initialPair x i := (distinct_pairs _ _ _).symm
  simp [ticket,q,(initial_inj x).eq_iff]

theorem names_eq (T : Labels x) (leg : Y x → B x ⊕ W) :
    names leg (picks T) = Set.range (leg ∘ indexLeg T) := by
  ext k
  constructor
  · rintro ⟨i,m,b,v⟩
    exact ⟨(⟨i,(mem_picks _ _).mp m⟩,b),v⟩
  · rintro ⟨⟨i,b⟩,v⟩
    exact ⟨i.val,(mem_picks _ _).mpr i.property,b,v⟩

theorem compatible_iff (T : Labels x) :
    Compatible leg (picks T) ↔ Function.Injective (leg ∘ indexLeg T) := by
  constructor
  · rintro h ⟨i,b⟩ ⟨j,d⟩ e
    obtain ⟨v,t⟩ := h _ ((mem_picks T i.val).mpr i.property) _
      ((mem_picks T j.val).mpr j.property) b d e
    exact Prod.ext (Subtype.ext v) t
  · intro h i hi j hj b d e
    have v := @h (⟨i,(mem_picks _ _).mp hi⟩,b) (⟨j,(mem_picks _ _).mp hj⟩,d) e
    exact ⟨congrArg (fun t : Legs T => t.1.val) v,congrArg Prod.snd v⟩

theorem legal_iff (T : Labels x) :
    Legal T leg ↔ Compatible leg (picks T) ∧
      ∀ i, i ∈ oldSet T ↔ inl i ∉ names leg (picks T) := by
  rw [Legal,valid_iff (fun h => h),compatible_iff,names_eq]
  simp [unused,Set.ext_iff]

theorem legal_ticket {A : Ticket x} (h : Compatible leg A) : Legal (ticket leg A) leg := by
  rw [legal_iff,picks_ticket]
  exact ⟨h,old_ticket _ _⟩

theorem ticket_legal {T : Labels x} (h : Legal T leg) : ticket leg (picks T) = T := by
  ext j
  rcases pair_cases x j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (old_ticket _ _ _).trans (((legal_iff T).mp h).2 i).symm
  · rw [← mem_picks,picks_ticket,mem_picks]

def points (x : Input F) (A : Ticket x) : ℤ := ∑ i ∈ A, scores x i.val

theorem score_eq (T : Labels x) : score x T = points x (picks T) := by
  let A := (picks T).image (candidatePair x)
  have sub : A ⊆ T := by
    intro i m
    obtain ⟨j,h,rfl⟩ := mem_image.mp m
    exact (mem_picks T j).mp h
  have e : ∑ i ∈ A, (even x).weight i = ∑ i ∈ T, (even x).weight i := by
    refine sum_subset sub ?_
    intro j hj no
    rcases pair_cases x j with ⟨i,rfl⟩|⟨i,rfl⟩
    · change tab (0:ℤ) (limit x) (price x) i.val = 0
      rw [tab_in _ _ (show i.val < limit x from (initialPair x i).isLt),price,ite_eq_left i.isLt]
    exact False.elim (no (mem_image_of_mem _ ((mem_picks _ _).mpr hj)))
  change -(∑ i ∈ T, (even x).weight i) = _
  rw [← e,show A = (picks T).image (candidatePair x) from rfl,sum_image (candidate_inj x).injOn,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  change -tab (0:ℤ) (limit x) (price x) (black x+i.val) = _
  rw [tab_in _ _ (show black x+i.val < limit x from (candidatePair x i).isLt),price,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..)),
    ite_eq_left (show black x+i.val < limit x from (candidatePair x i).isLt),Nat.add_sub_cancel_left,zero_sub,neg_neg]

end NR15.Tier.Builder
