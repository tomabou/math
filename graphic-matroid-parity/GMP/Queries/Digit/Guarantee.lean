import GMP.Queries.Digit.Inventory

/-!
# Semantic guarantee for a dynamically ordered reduction

The predicates refer to the multiset of all kept occurrences and
the multiset of final walks, also including repeated occurrences.
The same stored representation works for all subsequent admissible
queries independently of the order in which updates were performed.
-/

namespace GMP.Queries.Digit.Dynamic

variable {R A : Type} {M F j d N : ℕ} {f : A → List R} {s : Multiset (Row A)}
  {P : Multiset R} {W : Multiset (Walk R)} {p : ℕ → Bit} {r g : R → Bit}

theorem Shape.size (h : Shape F N j d f s P W) (pos : 0 < F) (ok : Legal M F j N f s) :
    P.card + N*F*2^j ≤ N*F*2^(j+d) ∧ W.card ≤ s.card := by
  induction h with
  | last => simp
  | @level A j d f P W xs h ih =>
    obtain ⟨head,tail⟩ := ih (ok.links pos)
    refine ⟨?_,tail.trans (next_card pos ok)⟩
    have hb := (expand_card (ok.heads pos)).trans (Nat.mul_le_mul_right _ tips_card)
    rw [Multiset.card_add,show j+(d+1) = (j+1)+d by omega]
    rw [pow_succ 2 j,← Nat.mul_assoc] at head
    omega

theorem Shape.origin (h : Shape F N j d f s P W) (pos : 0 < F) (ok : Legal M F j N f s) :
    (∀ i ∈ P, i ∈ expand f s) ∧ (∀ w ∈ W, ∀ i ∈ w.rows, i ∈ expand f s) := by
  induction h with
  | last =>
    refine ⟨by simp,?_⟩
    intro w hw a ha
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hw
    exact expand_mem.mpr ⟨x,hx,ha⟩
  | level xs _ ih =>
    obtain ⟨head,tail⟩ := ih (ok.links pos)
    refine ⟨?_,fun w hw i hi => carry_mem pos (tail w hw i hi)⟩
    intro i hi
    rcases Multiset.mem_add.mp hi with e|e
    · obtain ⟨x,hx,h⟩ := expand_mem.mp e
      exact expand_mem.mpr ⟨x,Multiset.mem_of_le (tips_le pos ok) hx,h⟩
    exact carry_mem pos (head i e)

theorem Shape.last_level (h : Shape F N j d f s P W) (pos : 0 < F)
    (ok : Legal M F j N f s) : ∀ w ∈ W, Level F (j+d) N w := by
  induction h with
  | last =>
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hw
    exact (ok.good x hx).2
  | @level A j d f P W xs h ih =>
    rw [show j+(d+1) = (j+1)+d by omega]
    exact ih (ok.links pos)

theorem Shape.trace (h : Shape F N j d f s P W) (pos : 0 < F)
    (input : ∀ x ∈ s, Trace p r g (render f x)) : ∀ w ∈ W, Trace p r g w := by
  induction h with
  | last =>
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hw
    exact input x hx
  | @level A j d f P W xs h ih =>
    apply ih
    intro w hw
    obtain ⟨x,hx,y,hy,rfl,e⟩ := next_mem pos f hw
    have same := congrArg Prod.fst e
    exact (input x hx).combine (input y hy) same

theorem Shape.lift (h : Shape F N j d f s P W) (pos : 0 < F) (ok : Legal M F j N f s)
    (keep : ∀ i ∈ P, r i = 0) (closed : ∀ w ∈ W, score r w = 0) :
    ∀ x ∈ s, score r (render f x) = 0 := by
  induction h with
  | last => exact fun x hx => closed _ (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)
  | level xs _ ih =>
    refine inventory_zero pos ok (fun i hi => keep i (Multiset.mem_add.mpr (.inl hi))) ?_
    exact ih (ok.links pos) (fun i hi => keep i (Multiset.mem_add.mpr (.inr hi))) closed

def original (a : R) : List R := [a]

structure Query (F N d : ℕ) (pending P : Multiset R) (W : Multiset (Walk R))
    (r g : R → Bit) : Prop where
  size : P.card + N*F ≤ N*F*2^d
  count : W.card ≤ pending.card
  subset : ∀ i ∈ P, i ∈ pending
  short : ∀ w ∈ W, w.rows.length ≤ 2^d
  closed : ∀ w ∈ W, w.src = w.dst
  witness : ∀ w ∈ W, score g w ≠ 0 → ∃ i ∈ w.rows, i ∈ pending ∧ r i ≠ 0
  complete : (∀ i ∈ P, r i = 0) → (∀ w ∈ W, score g w = 0) → ∀ i ∈ pending, r i = 0

theorem Shape.query {s : Multiset (Row R)} (h : Shape F N 0 d original s P W)
    (pos : 0 < F) (ok : Legal M F 0 N original s) (cover : N ≤ F^d)
    (input : ∀ x ∈ s, r x.2.2.2 = g x.2.2.2 + p x.2.1 + p x.2.2.1) :
    Query F N d (expand original s) P W r g := by
  have tr (x : Row R) (hx : x ∈ s) : Trace p r g (render original x) := by
    simpa [Trace,score,render,original] using input x hx
  have terms := h.trace pos tr
  have lvl := h.last_level pos ok
  rw [zero_add] at lvl
  have eq (w : Walk R) (hw : w ∈ W) := (terms w hw).closed ((lvl w hw).closed cover)
  have sizes := h.size pos ok
  have cc : (expand original s).card = s.card := by
    clear h ok input tr sizes
    induction s using Multiset.induction_on with
    | empty => simp [expand]
    | cons x s ih =>
      simp only [expand,Multiset.cons_bind,Multiset.card_add,Multiset.card_cons,
        Multiset.coe_card,render,original,List.length_singleton] at *
      omega
  have orig := h.origin pos ok
  refine ⟨by simpa using sizes.1,by rw [cc]; exact sizes.2,orig.1,
    fun w hw => (lvl w hw).short,fun w hw => (lvl w hw).closed cover,?_,?_⟩
  · intro w hw odd
    by_contra bad
    apply odd
    rw [← eq w hw]
    apply score_zero
    intro i hi
    by_contra ne
    exact bad ⟨i,hi,orig.2 w hw i hi,ne⟩
  · intro kept tested i hi
    obtain ⟨x,hx,e⟩ := expand_mem.mp hi
    simp only [render,original,List.mem_singleton] at e
    subst i
    simpa [render,original,score] using
      h.lift pos ok kept (fun w hw => (eq w hw).trans (tested w hw)) x hx

end GMP.Queries.Digit.Dynamic
