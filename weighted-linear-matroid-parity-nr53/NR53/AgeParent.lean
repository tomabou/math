import NR53.Visit

/-! The age of a live group is witnessed by the initial signal or a direction from an older group. Merging may decrease an earlier poster's age, which preserves strict descent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
variable {s t : State F H I} {S : Finset I} {n : ℕ} {p : H → I}

def Parents (R : Hubs D H) (s : State F H I) : Prop :=
  ∀ k, (s.rooms k).live → (s.rooms k).entry = D.c ∨
    ∃ j, s.list.used j ∧ (s.rooms (R.ofAxis j)).time < (s.rooms k).time ∧
      (s.rooms k).entry = D.B *ᵥ s.list.v j

theorem Stable.united_le (b : Stable E S s n) (h : R.pending s i) (u : R.validKeep s i k)
    (l : H) : (R.united s i k l).time ≤ (s.rooms l).time := by
  rw [united,weld]; split
  next c => exact ((b.active h).possible (Or.inl rfl) u c).le l
  · exact le_rfl

theorem united_source (s : State F H I) (R : Hubs D H) (i : I) (k l : H) :
    ∃ a, (R.united s i k l).time = (s.rooms a).time ∧
         (R.united s i k l).entry = (s.rooms a).entry := by
  rw [united,weld]; split
  · exact ⟨_,merge_time,merge_entry⟩
  · exact ⟨_,rfl,rfl⟩

theorem Parents.after (a : R.Parents s) (b : Stable E S s n)
    (v : R.Visit s n i t) : R.Parents t := by
  cases v with
  | skip => exact a
  | take h k p u y =>
    let N := R.united s i k
    let J := R.inserted s i
    let T := R.fire N (contact D J i) p n
    have q (l : H) (e : (s.rooms l).live) : (T l).time ≤ (s.rooms l).time := by
      unfold T
      rw [Board.stays ((b.united_live h u l).mpr e)]
      exact b.united_le h u _
    intro l d
    change (T l).live at d
    change (T l).entry = D.c ∨ ∃ j, J.used j ∧
      (T (R.ofAxis j)).time < (T l).time ∧ (T l).entry = D.B *ᵥ J.v j
    by_cases e : R.ignites N (contact D J i) l
    · have f : T l = _ := Board.born (p:=p) (n:=n) e
      rw [f]
      exact .inr ⟨i,Or.inl rfl,lt_of_le_of_lt (q _ h.1.1) (b.past _),rfl⟩
    have f : T l = N l := ite_eq_right e
    have r := united_source s R i k l
    obtain ⟨m,g,w⟩ := r
    rw [f,Cell.live,g] at d
    rw [f,g,w]
    rcases a _ d with z|⟨j,z,y,t⟩
    · exact .inl z
    · exact .inr ⟨j,Or.inr z,lt_of_le_of_lt (q _ (b.permits j z).1) y,
        by rw [t];unfold J inserted;rw [s.list.same h.2 z]⟩

end NR53.Skew.Hubs
