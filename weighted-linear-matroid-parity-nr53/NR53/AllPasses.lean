import NR53.Visit

/-! If the row potential does not change, a column inspection
can only transfer new work to a group already containing a row.
The column that triggered this transfer did not belong to such
a group before the inspection. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical

section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {s t : State F H I} {i j : I} {k l : H} {n : ℕ} {S : Finset I} {p : H → I}
namespace Stable
variable (b : Stable E S s n)

include b

theorem sees_small (a : i ∉ S) (h : (R.inserted s i).sees D i j) : j ∈ S := by
  have e := (b.inserted_color i).opposite (Or.inl rfl) h b.form (by intro x; simp)
  simpa [side,a] using e

theorem first_small (a : i ∉ S) (h : contact D (R.inserted s i) i j ≠ 0) : j ∈ S := by
  simpa [side,a] using b.new_signal i j h

variable (h : R.pending s i) (u : R.validKeep s i k)
  (w : R.SameRows S s (R.action s n i k p))

include h u w in
theorem no_fire :
    (R.action s n i k p).rooms = R.united s i k := by
  let r := contact D (R.inserted s i) i
  let M := R.united s i k
  have a : i ∉ S := fun m => h.2 (w.used _ m (Or.inl rfl))
  ext l
  change R.fire M r p n l = M l
  apply ite_eq_right
  intro e
  obtain ⟨j,y,q⟩ := e.2
  have v : (M (R.ofAxis j)).live :=
    (b.united_live h u _).mpr (w.live j (b.first_small a q)
      (Board.hit_live (Nat.zero_le _ |>.trans_lt (b.past (R.ofAxis j))) ⟨j,rfl,q⟩))
  exact e.1 (by rwa [← y])

include h u w in
theorem release (m : (R.action s n i k p).rooms (R.ofAxis j) ≠ s.rooms (R.ofAxis j)) :
    ¬R.near S s i ∧ R.near S (R.action s n i k p) j := by
  have a : i ∉ S := fun z => h.2 (w.used _ z (Or.inl rfl))
  rw [b.no_fire h u w] at m
  unfold united weld at m
  split at m
  next e =>
    have r : hit s.rooms (R.collect s.rooms (R.inserted s i) i) (R.ofAxis j) := by
      by_contra y
      exact m (ite_eq_right y)
    obtain ⟨v,c,d⟩ := e
    have y := b.sees_small a c
    have eq : R.united s i k (R.ofAxis i) = R.united s i k (R.ofAxis v) :=
      b.board.weld_hit c _
    constructor
    · rintro ⟨l,q,f⟩
      have z : s.rooms (R.ofAxis v) = s.rooms (R.ofAxis l) := by
        apply w.agree v y l q
        rw [b.no_fire h u w,← eq]
        exact weld_congr f _
      exact d (congrArg Cell.pin (z.trans f.symm))
    · refine ⟨v,y,?_⟩
      rw [b.no_fire h u w]
      have g : R.conflict s.rooms (R.inserted s i) i := ⟨v,c,d⟩
      unfold united weld
      rw [ite_eq_left g,merge,merge,ite_eq_left r,ite_eq_left (collect_hit c)]
  · exact (m rfl).elim

theorem quiet (a : R.Visit s n i t) (m : R.rankAt S s = R.rankAt S t) (q : R.pending t j)
    (r : ¬R.pending s j) : R.pending s i ∧ ¬R.near S s i ∧ R.near S t j := by
  have g := b.grows a
  have d := (g.count b.board S).2 m
  have e : t.rooms (R.ofAxis j) ≠ s.rooms (R.ofAxis j) := by
    intro u
    apply r
    refine ⟨?_,mt (g.used _) q.2⟩
    have v := q.1
    simp only [Hubs.permits,u] at v
    exact v
  cases a with
  | skip => exact (e rfl).elim
  | take v k p k' _ => exact ⟨v,b.release v k' d e⟩

end Stable
end

/-! A pass visits each axis in an arbitrary order. If the row
potential is unchanged, only work incident with row groups remains.
A second unchanged pass then leaves nothing to do. -/
section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} (R : Hubs D H) {E : R.Resolution}
  (S : Finset I) (s : State F H I)

def NearAll := ∀ i, R.pending s i → R.near S s i
def Finished := ∀ i, ¬R.pending s i

variable {R S s} {t v : State F H I} {n l m : ℕ} {i : I} {B : Finset I}

theorem Stable.end_test (a : Stable E S s n) (h : R.Finished s) :
    Sealed E s.rooms s.list :=
  a.toClear.close (fun i p => by by_contra u; exact h i ⟨p,u⟩)

structure Portion (E : R.Resolution) (S : Finset I) (s : State F H I)
    (B : Finset I) (t : State F H I) (m : ℕ) : Prop where
  ok : Stable E S t m
  idle : R.Finished s → s = t
  mono : R.rankAt S s ≤ R.rankAt S t
  first : R.rankAt S s = R.rankAt S t →
    ∀ i ∈ B, R.pending t i → R.near S t i
  second : R.rankAt S s = R.rankAt S t → R.NearAll S s →
    R.NearAll S t ∧ ∀ i ∈ B, ¬ R.pending t i

namespace Portion
theorem empty (a : Stable E S s n) : Portion E S s ∅ s n :=
  ⟨a,fun _ => rfl,le_rfl,by simp,fun _ h => ⟨h,by simp⟩⟩

theorem step (a : Portion E S s B t m) (q : R.Visit t m i v) :
    Portion E S s (insert i B) v (m+1) := by
  have g := a.ok.grows q
  have w := (g.count a.ok.board S).1
  have r := a.mono
  refine ⟨a.ok.after q,?_,r.trans w,?_,?_⟩
  · intro h
    have e := a.idle h
    subst t
    cases q with
    | skip => rfl
    | take y _ _ _ _ => exact (h i y).elim
  · intro e j h p
    have d := a.ok.quiet q (by omega) p
    rcases mem_insert.mp h with rfl|u
    · exact (q.settles p).elim
    by_cases z : R.pending t j
    · exact g.near (a.first (by omega) j u z)
    · exact (d z).2.2
  · intro e h
    obtain ⟨u,y⟩ := a.second (by omega) h
    have b (j : I) (p : R.pending v j) : R.pending t j := by
      by_contra z
      obtain ⟨d,f,_⟩ := a.ok.quiet q (by omega) p z
      exact f (u i d)
    refine ⟨fun j p => g.near (u j (b j p)),?_⟩
    intro j hj p
    rcases mem_insert.mp hj with rfl|m
    · exact q.settles p
    · exact y j m (b j p)

theorem two (a : Portion E S s univ t l) (b : Portion E S t univ v m) :
    R.rankAt S s < R.rankAt S v ∨ R.Finished v := by
  have p := a.mono
  have q := b.mono
  rcases lt_or_eq_of_le (p.trans q) with h|h
  · exact Or.inl h
  · have e : R.NearAll S t := fun i => a.first (by omega) _ (mem_univ _)
    exact Or.inr fun i => (b.second (by omega) e).2 i (mem_univ i)

end Portion

end

/-! A flat loop of 2(3m+1) passes is sufficient, where m is the
number of axes on the small side. Each direction is issued at most
once, independently of the order used in consecutive passes. -/
section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {s : ℕ → State F H I} {S : Finset I} {j : ℕ → I} {N : ℕ}

def duration (N m : ℕ) := (3*m+1)*(N+N)

structure History (E : R.Resolution) (S : Finset I) (s : ℕ → State F H I)
    (j : ℕ → I) : Prop where
  base : Stable E S (s 0) 2
  step : ∀ i, R.Visit (s i) (2+i) (j i) (s (i+1))

namespace History
variable (h : History E S s j)
include h

theorem stable (n) : Stable E S (s n) (2+n) := by
  induction n with
  | zero => exact h.base
  | succ n ih => exact ih.after (h.step n)

theorem taken (n m : ℕ) :
    Portion E S (s n) ((range m).image fun i => j (n+i)) (s (n+m)) (2+(n+m)) := by
  induction m with
  | zero => simpa using Portion.empty (h.stable n)
  | succ m ih =>
    rw [range_add_one,image_insert]
    exact ih.step (h.step (n+m))

variable (c : ∀ a, ∀ i : I, ∃ k < N, j (a+k) = i)
include c

theorem whole (n) : Portion E S (s n) univ (s (n+N)) (2+(n+N)) := by
  have e : (range N).image (fun i => j (n+i)) = univ :=
    eq_univ_of_forall fun i => by
      obtain ⟨k,a,q⟩ := c n i
      exact mem_image.mpr ⟨k,mem_range.mpr a,q⟩
  rw [← e]; exact h.taken n N

theorem bound (b : ℕ) :
    R.Finished (s (b*(N+N))) ∨ b ≤ R.rankAt S (s (b*(N+N))) := by
  induction b with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ b ih =>
    let n := b*(N+N)
    have a := h.whole c n
    have d := h.whole c (n+N)
    rw [Nat.succ_mul,← Nat.add_assoc]
    rcases ih with e|e
    · left
      have v := a.idle e
      have u : R.Finished (s (n+N)) := v ▸ (show R.Finished (s n) from e)
      exact (d.idle u) ▸ u
    · rcases a.two d with w|w
      · exact Or.inr (Nat.lt_of_le_of_lt e w)
      · exact Or.inl w

theorem sealed_result : Sealed E (s (duration N S.card)).rooms (s (duration N S.card)).list := by
  apply (h.stable _).end_test
  exact (h.bound c (3*S.card+1)).resolve_right
    (not_le.mpr (Nat.lt_succ_of_le (R.rankAt_le S _)))

end History

end

end NR53.Skew.Hubs
