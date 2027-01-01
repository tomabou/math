import FastLDMI.Blocking.Prefer

/-!
Invariants for the monotone per-column cursor. A stored cursor is just
a list tail. The discarded prefix in `Cleared` is a proof witness.
-/

namespace FastLDMI.Blocking.Root

variable {K X Y : Type} [Field K] {R S : Reach X} {A : X → Y → K}
  {L T : List X} {live : X → Bool} {c : X → X} {e f : X} {p q j : Y}

def Cleared (L : List X) (R : Reach X) (A : X → Y → K) (j : Y) (T : List X) : Prop :=
  ∃ P, L = P ++ T ∧ ∀ u ∈ P, R.live u → A u j = 0

theorem cleared_start : Cleared L R A j L := ⟨[],rfl,by simp⟩

theorem Cleared.tail (z : Cleared L R A j T) : T <:+ L := by
  obtain ⟨P,rfl,_⟩ := z
  exact List.suffix_append _ _

theorem Cleared.advance {x : X} (z : Cleared L R A j (x::T))
    (h : R.live x → A x j = 0) : Cleared L R A j T := by
  obtain ⟨P,rfl,zero⟩ := z
  refine ⟨P++[x],by simp,?_⟩
  intro u hu
  rcases List.mem_append.mp hu with a|a
  · exact zero u a
  · simpa only [List.mem_singleton.mp a] using h

theorem Cleared.keep [DecidableEq X] (z : Cleared L R A j T)
    (ok : R.Sound c) (table : ∀ u, R.live u → live u)
    (pick : Pick live c (pairAt A p q) L e f)
    (s : Survives R S e f) :
    Cleared L S (reduce A e f p q) j T := by
  obtain ⟨P,rfl,zero⟩ := z
  refine ⟨P,rfl,?_⟩
  intro u hu l
  obtain ⟨a,b⟩ := pick.preferred u (table u (s.live l)) (ok (s.first l)) (ok (s.second l))
  have pref := List.prefix_append P T
  have cond (x : X) (g : R.live x) :
      A x j = 0 ∨ (P++T).idxOf u < (P++T).idxOf x := by
    by_cases k : x ∈ P
    · exact Or.inl (zero x k g)
    · exact Or.inr (lt_of_lt_of_le ((pref.mem_iff_idxOf_lt_length _).mp hu)
        (le_of_not_gt (mt (pref.mem_iff_idxOf_lt_length _).mpr k)))
  have za : alpha A e f p q u * A e j = 0 := by
    rcases cond e (R.left s.pivot) with g|g
    · rw [g,mul_zero]
    · unfold alpha
      rw [show minor A u f p q = 0 from a g,zero_div,zero_mul]
  have zb : beta A e f p q u * A f j = 0 := by
    rcases cond f (R.right s.pivot) with g|g
    · rw [g,mul_zero]
    · unfold beta
      rw [show minor A e u p q = 0 from b g,zero_div,zero_mul]
  rw [reduce,za,zb,zero u hu (s.live l),sub_zero,sub_zero]

def Ready (L : List X) (R : Reach X) (A : X → Y → K) (j : Y) (T : List X) : Prop :=
  Cleared L R A j T ∧ ∀ x t, T = x :: t → R.live x ∧ A x j ≠ 0

theorem Ready.live_iff (h : Ready L R A j T) (contain : ∀ u, R.live u → u ∈ L) :
    (R.push A).live j ↔ T ≠ [] := by
  constructor
  · rintro ⟨u,l,n⟩ rfl
    obtain ⟨P,eq,z⟩ := h.1
    have k := contain u l
    rw [eq,List.append_nil] at k
    exact n (z u k l)
  · cases T with
    | nil => simp
    | cons x t => exact fun _ => ⟨x,h.2 _ _ rfl⟩

variable [DecidableEq K]

def resume (live : X → Bool) (A : X → Y → K) (j : Y) : List X → List X
  | [] => []
  | x::t => if live x ∧ A x j ≠ 0 then x::t else resume live A j t

theorem resume_ready (table : ∀ u, R.live u ↔ live u) (z : Cleared L R A j T) :
    Ready L R A j (resume live A j T) := by
  induction T with
  | nil => exact ⟨z,by simp [resume]⟩
  | cons x t ih =>
    rw [resume]
    split
    · next good =>
        refine ⟨z,?_⟩
        intro u r eq
        cases eq
        exact ⟨(table _).mpr good.1,good.2⟩
    · next bad => exact ih (z.advance fun l => not_ne_iff.mp fun n => bad ⟨(table _).mp l,n⟩)

theorem resume_length : (resume live A j T).length ≤ T.length := by
  induction T with
  | nil => simp [resume]
  | cons x t ih =>
    rw [resume]
    split <;> simp [Nat.le_succ_of_le,ih]

end FastLDMI.Blocking.Root
