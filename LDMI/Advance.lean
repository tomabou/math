import LDMI.Changes

/-! No two consecutive ties. A first possibly modified active point
would produce a contact in the next stopped forest. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {z : Site V} {x y i j k h b : V} {t T : Wood V} {A B C : Stop I z}
  {P : Finset V} {D : V → Prop} {M : Mat V K}
set_option linter.unusedSectionVars false

theorem Changes.idle (c : Changes A M P D) (n : ¬A.t.visited A.r.d j) : ¬ D j := by
  intro h
  obtain ⟨k,hk,e⟩ := c.touched j h
  have s := (Wood.mem_fwd.mp (c.part hk)).1
  exact n (A.halt.visited (A.t.seen_node s) (A.halt.inside_area s e))

theorem Plateau.clean (p : Plateau A B) (c : Changes A B.r.A P D)
    (hi : i ∈ A.t.active) : ¬ D i := by
  classical
  intro d
  let S := A.t.active.filter D
  have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨hi,d⟩⟩
  obtain ⟨j,hj,first⟩ := exists_min_image S (depth A.t.active A.t.lt) ne
  obtain ⟨aj,dj⟩ := mem_filter.mp hj
  obtain ⟨k,hk,g⟩ := c.touched _ dj
  have fk := c.part hk
  have pa := A.parent_on fk
  have s := (Wood.mem_fwd.mp fk).1
  have eq := A.interior fk g
  have lt : A.t.lt (A.t.par k) j := (A.halt.parent k s).before _ (by rw [← eq]; exact A.halt.key aj)
  have off : ¬D (A.t.par k) :=
    fun m => (A.halt.ord.depth_lt pa aj lt).not_ge (first _ (mem_filter.mpr ⟨pa,m⟩))
  have diff : A.t.own (A.t.par k) ≠ A.t.own j := by
    rw [eq]
    intro h
    have u := A.halt.home pa
    rw [h] at u
    exact A.halt.par_out s u
  exact p.contact pa aj diff (c.appears k fk j g dj off)

theorem Plateau.not_clear (p : Plateau A B) : ¬Cleared A.r A.t := by
  intro h
  obtain ⟨D,c⟩ := edits_changes p.edits p.forward.subset h
  have hit := A.hit
  generalize eq : A.δ = d at hit
  cases hit with
  | one act room idle edge =>
    have e := A.halt.move_tight_one act room idle edge eq
    exact p.reach act room idle ((c.fixed _ (A.next_live act) _
      (A.halt.room_live room) (p.clean c act) (c.idle idle)).mpr e)
  | two left right diff edge =>
    have e := A.halt.move_tight_two left right diff edge eq
    exact p.contact left right diff ((c.fixed _ (A.next_live left) _
      (A.next_live right) (p.clean c left) (p.clean c right)).mpr e)
  | reverse s => exact (p.rev_pos s).ne eq
  | inner m => exact (p.inner_pos m).ne eq

theorem Follows.advance (p : Follows A B) (q : Follows B C) : A.potential < C.potential := by
  rcases lt_or_eq_of_le p.increase with e|e
  · exact e.trans_le q.increase
  rcases lt_or_eq_of_le q.increase with g|g
  · exact e.trans_lt g
  exact False.elim ((Plateau.not_clear ⟨q,g⟩) (Plateau.clear ⟨p,e⟩))

/-- The rank can be updated locally. The extra bit remembers whether
the last comparison was an equality. -/
def Stop.rank (a : Stop I z) (tied : Bool) : ℕ :=
  (2 * ((Fintype.card V : ℤ) - a.potential)).toNat + if tied then 0 else 1

theorem Stop.rank_le (a : Stop I z) (tied : Bool) : a.rank tied ≤ 6 * Fintype.card V + 1 := by
  have := a.lower
  unfold rank; split <;> omega

theorem Follows.drop (p : Follows A B) (tied : Bool)
    (prior : tied → ∃ D, Plateau D A) :
    B.rank (decide (A.potential = B.potential)) < A.rank tied := by
  have l := p.increase
  have h := B.upper
  have u : tied → A.potential < B.potential := by
    intro e
    obtain ⟨D,q⟩ := prior e
    have g := q.next.advance p
    rwa [q.eq] at g
  unfold Stop.rank
  simp only [decide_eq_true_eq]
  split_ifs <;> grind

end LDMI
