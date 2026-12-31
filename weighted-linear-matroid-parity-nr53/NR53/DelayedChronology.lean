import NR53.DelayedChain

/-! A completed run carries its entire temporal prefix and consecutive stamps. Chronological queries need no sort. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}
variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}
variable {P : I → Prop} {N : Table F H I} {G : Posted F I} {τ : I → ℕ}
  {B : Set I}
variable {u v w : Desk F H I} {r : ℕ}

theorem Move.chronology (d : Move R A P u v) :
    u.next ≤ v.next ∧ ∀ j, v.L.used j → v.order j < u.next →
      u.L.used j ∧ u.order j = v.order j := by
  cases d with
  | wake => exact ⟨le_rfl,fun _ h _ => ⟨h,rfl⟩⟩
  | rise => exact ⟨le_rfl,fun _ h _ => ⟨h,rfl⟩⟩
  | issue _ _ c _ _ =>
    refine ⟨Nat.le_succ _,?_⟩
    simp only [Desk.addAt]
    rintro j (rfl|h) t
    · rw [Function.update_self] at t; exact t.false.elim
    · exact ⟨h,(stay c h).symm⟩

theorem Chain.chronology (d : Chain R A P u v r) :
    u.next ≤ v.next ∧ ∀ j, v.L.used j → v.order j < u.next →
      u.L.used j ∧ u.order j = v.order j := by
  induction d with
  | nil => exact ⟨le_rfl,fun _ h _ => ⟨h,rfl⟩⟩
  | step _ t h =>
    refine ⟨h.1.trans t.chronology.1,fun _ c a => ?_⟩
    obtain ⟨b,p⟩ := t.chronology.2 _ c (a.trans_le h.1)
    obtain ⟨f,l⟩ := h.2 _ b (p.trans_lt a)
    exact ⟨f,l.trans p⟩

theorem Chain.prior (d : Chain R A P u v r) (f : Fresh u.L u.order u.next)
    (a : u.L.used i) (e : v.L.used j) (l : v.order j < v.order i) : u.L.used j :=
  (d.chronology.2 j e (l.trans (((d.kept a).2.2).trans_lt (f.2 _ a)))).1

def counted (L : Posted F I) := (univ.filter L.used).card

theorem Chain.issued (d : Chain R A P u v r) :
    v.next + counted u.L = u.next + counted v.L := by
  induction d with
  | nil => rfl
  | step _ t h =>
    cases t with
    | wake => exact h
    | rise => exact h
    | @issue i _ _ _ c _ _ =>
      simp only [Desk.addAt]
      have m (L : Posted F I) (x : I → F) (a : ¬L.used i) :
          counted (L.add i x) = counted L + 1 := by
        unfold counted
        have e : univ.filter (L.add i x).used = insert i (univ.filter L.used) := by
          ext j; simp only [mem_insert,mem_filter,mem_univ,true_and]; rfl
        rw [e,card_insert_of_notMem (by simp [a])]
      rw [m _ _ c]
      omega

/-! A live part outside the full components cannot be merged or have its entry replaced. A pending hub of such a part admits no pressure move. -/
theorem Good.stable (b : Good E A P u) (d : Move R A P u v)
    (e : ¬E.full k) (l : (u.M k).live) : v.M k = u.M k := by
  have y : ¬(v.M k).wide := mt ((b.follow d).frame.large k) e
  cases d with
  | wake _ _ h _ => exact wake_live h l
  | rise =>
    simp only [Desk.pullAt,pull,merge] at y ⊢
    split_ifs at y ⊢ <;> first | rfl | exact (y trivial).elim
  | issue =>
    simp only [Desk.addAt,finish] at y ⊢
    split_ifs at y ⊢ <;> try rfl
    simp only [merge] at y ⊢
    split_ifs at y ⊢ <;> first | rfl | exact (y trivial).elim

theorem Chain.living (d : Chain R A P u v r) (b : Good E A P u)
    (l : (u.M k).live) : (v.M k).live := by
  induction d with
  | nil => exact l
  | step p h ih => exact (p.good b).live h _ ih

theorem Chain.stable (d : Chain R A P u v r) (b : Good E A P u)
    (e : ¬E.full k) (l : (u.M k).live) : v.M k = u.M k := by
  induction d with
  | nil => rfl
  | step p h ih => exact ((p.good b).stable h e (p.living b l)).trans ih

theorem Chain.only_hub (d : Chain R A P u v r) (b : Good E A P u) (e : ¬E.full k)
    (p : ∀ i ∈ A, R.permits u.M i → ¬u.L.used i → i = R.hub k)
    (g : ∀ l, (v.M l).live → (u.M l).live) :
    v.L.used (R.hub k) ∨ v = u := by
  induction d with
  | nil => exact .inr rfl
  | @step w v s q h ih =>
    rcases ih (fun l t => g l ((q.good b).live h _ t)) with t|rfl
    · exact .inl (h.used _ t)
    cases h with
    | @wake i t z _ _ c f =>
      have y : (wake R w.M i t z (R.ofAxis i)).live := by
        rw [wake_here];exact b.frame.pos f.issued
      exact (c (g _ y)).elim
    | @rise i j a o c l _ _ =>
      have y := (b.frame.through_parent o l).1
      rw [p i a o c,R.own] at y
      exact (e y).elim
    | @issue i l a o c _ _ => exact .inl (.inl (p i a o c).symm)

/-! Once a hub is posted its strict prefix cannot grow. This also applies to a batch where it is the unique new post. -/
def PriorHit (D : Family F I U) (u : Desk F H I) (h i : I) :=
  D.c i ≠ 0 ∨ ∃ j, u.L.used j ∧ u.order j < u.order h ∧ (D.B *ᵥ u.L.v j) i ≠ 0

theorem Chain.old_hit (d : Chain R A P u v r) (b : Fresh u.L u.order u.next)
    (h : u.L.used j) (e : PriorHit D v j i) : PriorHit D u j i := by
  rcases e with e|⟨l,a,c,z⟩
  · exact .inl e
  have m := d.prior b h a c
  rw [(d.kept m).2.2,(d.kept h).2.2] at c
  rw [(d.kept m).2.1] at z
  exact .inr ⟨l,m,c,z⟩

theorem Chain.was_heard (d : Chain R A P u v r)
    (h : ∀ i, v.L.used i ↔ i = j ∨ u.L.used i)
    (e : PriorHit D v j i) : Heard D u.L u.order i := by
  rcases e with e|⟨l,v,c,z⟩
  · exact ⟨1,_,.inl ⟨rfl,rfl⟩,e⟩
  have m := (h l).mp v |>.resolve_left (fun b => c.ne (congrArg _ b))
  rw [(d.kept m).2.1] at z
  exact ⟨_,_,.inr ⟨l,m,rfl,rfl⟩,z⟩

theorem Good.hub_available (b : Good E A P u) (e : ¬E.full k) (t : (u.M k).live) :
    R.permits u.M (R.hub k) := by
  have d := mt (b.frame.large k) e
  simp [Hubs.permits,R.own,t,d]

theorem Good.just_awake (b : Good E A P u)
    (p : ∀ l ∈ A, R.permits u.M l → u.L.used l)
    (a : ¬(u.M (R.ofAxis i)).live)
    (f : First D u.L u.order i t x) (e : ¬E.full (R.ofAxis i)) :
    ∀ j ∈ A, R.permits (wake R u.M i t x) j → ¬u.L.used j → j = R.hub (R.ofAxis i) := by
  intro j l d q
  by_cases h : R.ofAxis j = R.ofAxis i
  · have n := mt ((b.frame.woken a f).large _) e
    simp only [Hubs.permits,h,n,↓reduceIte] at d
    exact d.2
  have w : R.permits u.M j := by simpa only [Hubs.permits,wake_away h] using d
  exact (q (p j l w)).elim

end Delayed

end NR53.Skew.Hubs
