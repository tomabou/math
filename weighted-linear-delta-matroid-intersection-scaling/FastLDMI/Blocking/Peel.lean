import FastLDMI.Blocking.Trail

/-!
Converse to (B6). Peeling a single forced outer edge removes one
record while the exposed grade lies strictly inside the remaining
interval. At the upper endpoint the peeled minor is exactly a Gold
witness. This proves the width restriction without a separate counting
argument for every layer.
-/

namespace FastLDMI.Blocking.Records
open LDMI Pf Finset
noncomputable section

variable {U K : Type} [Field K] [DecidableEq U] [Fintype U]
    {R : Records U K} {P Q : Finset U} {o u x y i : U} {t : ℤ}

theorem tailGroup.peel (h : R.tailGroup o P) (hi : i ∈ P)
    (nz : cof R.A (insert o P) i ≠ 0) :
    ∃ y ∈ P, Edge R.A o y ∧ R.g y = R.D-R.g o ∧ y ≠ i ∧ Reg R.A (P \ {y,i}) := by
  have io : i ≠ o := by rintro rfl; exact h.out hi
  obtain ⟨_,reg⟩ := (cof_ne R.alt).mp nz
  obtain ⟨y,hy,edge⟩ := reg.row R.alt (mem_erase.mpr ⟨io.symm,mem_insert_self ..⟩)
  obtain ⟨yi,hy⟩ := mem_erase.mp hy
  have gy : R.g y = R.D-R.g o := by have := R.contact edge; omega
  refine ⟨y,(mem_insert.mp hy).resolve_left (R.alt.ne edge).symm,edge,gy,yi,?_⟩
  have r := (leaf_cof R.alt (mem_insert_self ..) hy (mem_insert_of_mem hi)
    io yi.symm edge (Group.no_inside h gy (by omega))).mp nz
  have z := h.out
  rw [show ((insert o P \ {o,y}).erase i) = P \ {y,i} from by ext; grind] at r
  exact r

theorem tailGroup.drop (h : R.tailGroup o P) (hi : i ∈ P)
    (nz : cof R.A (insert o P) i ≠ 0) (gt : R.g i < R.D-R.g o) :
    ∃ x ∈ R.E, ∃ Q, R.g x = R.g o + 1 ∧ Edge R.A o (R.m x) ∧
      R.tailGroup x Q ∧ cof R.A (insert x Q) i ≠ 0 ∧
      P = {x,R.m x} ∪ Q ∧ Q.card < P.card := by
  obtain ⟨y,hy,edge,gy,yi,reg⟩ := h.peel hi nz
  have hx := Group.pairs h |>.mem hy
  have inv := Group.pairs h |>.inv hy
  have nxy := Group.pairs h |>.ne hy
  have gx : R.g (R.m y) = R.g o + 1 := by
    have := R.record (Group.sub h hy)
    omega
  let Q := P \ {y,R.m y}
  refine ⟨R.m y,Group.sub h hx,Q,gx,inv.symm ▸ edge,?_,?_,?_,?_⟩
  · have v := Group.remove h hy
    refine ⟨v.sub,v.pairs,?_⟩
    intro j hj
    by_cases e : j = i
    · rw [e]; omega
    have ht : j ∈ P \ {y,i} := by unfold Q at hj; grind
    obtain ⟨k,hk,z⟩ := reg.row R.alt ht
    have lo := h.above (sdiff_subset hk)
    have := R.contact z
    omega
  · rw [cof_ne R.alt]
    unfold Q
    rw [show (insert (R.m y) (P \ {y,R.m y})).erase i = P \ {y,i} from by ext; grind]
    exact ⟨by grind,reg⟩
  · unfold Q; rw [inv]; ext; grind
  · apply card_lt_card
    refine ⟨sdiff_subset,fun sub => ?_⟩
    have := sub hy
    simp [Q] at this

theorem tailGroup.high (h : R.tailGroup o P) (hi : i ∈ P)
    (nz : cof R.A (insert o P) i ≠ 0) (eq : R.g i = R.D-R.g o) :
    ∃ y, Edge R.A o y ∧ R.Gold (R.g i) y i P := by
  obtain ⟨y,hy,edge,gy,yi,reg⟩ := h.peel hi nz
  rw [eq]
  exact ⟨y,edge,h,hy,hi,gy,eq,yi,reg⟩

def Direction (R : Records U K) (o : U) (t : ℤ) (P : Finset U) (b : U → K) : Prop :=
  (∃ u, R.Trail o u P ∧ R.g u = t ∧ b = basis u) ∨
  ∃ u x y S T, R.Trail o u S ∧ R.g u = R.D-t ∧ R.Gold t x y T ∧ P = S ∪ T ∧
    (Edge R.A u x ∨ Edge R.A u y) ∧ b = bend R.A u x y

theorem Direction.step {b : U → K} (hx : x ∈ R.E) (g : R.g x = R.g o + 1)
    (e : Edge R.A o (R.m x)) (k : R.Direction x t P b) :
    R.Direction o t ({x,R.m x} ∪ P) b := by
  rcases k with ⟨u,l,eq,z⟩|⟨u,i,j,S,T,l,eq,gold,rfl,edge,z⟩
  · exact Or.inl ⟨u,.step hx g e l,eq,z⟩
  exact Or.inr ⟨u,i,j,_,T,.step hx g e l,eq,gold,(union_assoc ..).symm,edge,z⟩

theorem Direction.sound {b : U → K} (k : R.Direction o t P b) :
    R.tailGroup o P ∧ Ray (cof R.A (insert o P)) b ∧
    (∃ i, b i ≠ 0 ∧ R.g i = t) := by
  rcases k with ⟨u,l,eq,rfl⟩|⟨u,i,j,S,T,l,eq,gold,rfl,edge,rfl⟩
  · exact ⟨l.direction.1,l.direction.2,u,by simp [basis],eq⟩
  obtain ⟨grp,dir⟩ := l.turn gold eq edge
  refine ⟨grp,dir,?_⟩
  rcases edge with ex|ey
  · exact ⟨j,by rw [bend_right gold.ne]; exact ex,gold.ylevel⟩
  exact ⟨i,by rw [bend_left gold.ne,neg_ne_zero]; exact ey,gold.xlevel⟩

theorem Direction.count {b : U → K} (k : R.Direction o t P b) :
    (P.card:ℤ) = 2*(t-R.g o) := by
  obtain ⟨h,d,i,nz,rfl⟩ := k.sound
  exact h.count ((d.ne _).mpr nz)

theorem direction_of_cof {o : U} {P : Finset U} (lo : 2 * R.g o ≤ R.D) (h : R.tailGroup o P)
    (nz : cof R.A (insert o P) i ≠ 0) : ∃ b, R.Direction o (R.g i) P b := by
  by_cases e : i = o
  · subst i
    have eq := h.count nz
    have emp : P = ∅ := card_eq_zero.mp (by omega)
    subst P
    exact ⟨basis o,Or.inl ⟨o,.start o lo,rfl,rfl⟩⟩
  have hi := (mem_insert.mp ((cof_ne R.alt).mp nz).1).resolve_left e
  have up := Group.level h hi
  have low := h.above hi
  rcases up.eq_or_lt with eq|gt
  · obtain ⟨y,edge,gold⟩ := h.high hi nz eq
    exact ⟨_,Or.inr ⟨o,y,i,∅,P,.start o lo,by omega,gold,(empty_union _).symm,Or.inl edge,rfl⟩⟩
  · obtain ⟨x,hx,Q,g,z,w,nz',eq,lt⟩ := h.drop hi nz gt
    obtain ⟨b,d⟩ := direction_of_cof (by omega) w nz'
    rw [eq]
    exact ⟨_,d.step hx g z⟩
termination_by P.card

end
end FastLDMI.Blocking.Records
