import GMP.Time.Pop
import GMP.Time.Search.Represent

/-!
# Selecting the next event from a sparse array

The selector need have available only a prefix through the next live
event. In particular, the cursor can be used on a freshly drained
high turn and its discarded portion need never be inspected again.
-/

namespace GMP.Search.Ordered

open UMP.HI

variable {S V K X Q : Type} [LinearOrder K] {A : Grid K S V} {s : S}

theorem Grid.exists_first (L : A.Law) (I : A.inv s) {z : K} (live : A.live s z) :
    ∃ k, A.First s k := by
  classical
  let active := A.keys.toFinset.filter (A.live s)
  have mem : ∀ k, A.live s k → k ∈ active := fun k h =>
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (L.covered I h),h⟩
  have ne : active.Nonempty := ⟨z,mem z live⟩
  exact ⟨active.min' ne,(Finset.mem_filter.mp (active.min'_mem ne)).2,
    fun k h => active.min'_le k (mem k h)⟩

def pending (c : Cost.Cursor X K) := c.1.2.toList.drop c.2

omit [LinearOrder K] in
theorem pending_at {x : X} {a : Array K} {i : ℕ} {k : K}
    (h : k ∈ pending ((x,a),i)) : ∃ j, i ≤ j ∧ a[j]? = some k := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
  simp only [pending,List.getElem?_drop,Array.getElem?_toList] at hj
  exact ⟨i+j,Nat.le_add_right _ _,hj⟩

/-- Only a scalar test on a stored key is used by the selector.
The first-event coverage will be proved separately for the two phases. -/
structure Buffer (A : Grid K S V) (s : S) (test : X × K → Cost.Run Bool)
    (d : K) (c : Cost.Cursor X K) : Prop where
  inside : c.2 ≤ c.1.2.size
  ordered : ∀ ⦃i j k l⦄, c.2 ≤ i → i ≤ j → c.1.2[i]? = some k →
    c.1.2[j]? = some l → k ≤ l
  accepts : ∀ ⦃i k⦄, c.2 ≤ i → c.1.2[i]? = some k →
    ((Cost.Seek.guard test d c.1.1 c.1.2 i).1 = true ↔ A.live s k)

def selected (test : X × K → Cost.Run Bool) (d : K) (c : Cost.Cursor X K) :=
  Cost.Seek.key (Cost.Seek.pop test d c).1

def Offered (A : Grid K S V) (s : S) (xs : List K) : Prop :=
  ∀ ⦃k⦄, A.First s k → k ∈ xs

namespace Buffer

variable {test : X × K → Cost.Run Bool} {d : K} {c : Cost.Cursor X K}

theorem stops (B : Buffer A s test d c) (L : A.Law) (I : A.inv s)
    (events : Offered A s (pending c)) :
    match selected test d c with
    | none => ∀ k, ¬A.live s k
    | some k => A.First s k := by
  obtain ⟨⟨x,a⟩,i⟩ := c
  obtain ⟨j,found,key,_,_⟩ := Cost.Seek.pop_spec test d x a B.inside
  have earliest : ∀ k, A.First s k → ∃ l, j ≤ l ∧ a[l]? = some k := by
    intro k hk
    obtain ⟨l,le,mem⟩ := pending_at (events hk)
    refine ⟨l,le_of_not_gt ?_,mem⟩
    intro lt
    have ok := (B.accepts le mem).mpr hk.1
    exact Bool.false_ne_true ((found.skipped l le lt).symm.trans ok)
  unfold selected
  rw [key]
  cases entry : a[j]? with
  | none =>
    intro k live
    obtain ⟨z,hz⟩ := Grid.exists_first L I live
    obtain ⟨l,le,mem⟩ := earliest z hz
    have empty := Array.getElem?_eq_none_iff.mp entry
    have size := (Array.getElem?_eq_some_iff.mp mem).choose
    omega
  | some k =>
    have size := (Array.getElem?_eq_some_iff.mp entry).choose
    have live := (B.accepts found.start entry).mp (found.live size)
    obtain ⟨z,hz⟩ := Grid.exists_first L I live
    obtain ⟨l,le,mem⟩ := earliest z hz
    exact ⟨live,fun y hy => (B.ordered found.start le entry mem).trans (hz.2 y hy)⟩

/-- Each test is billed to one removed candidate or to the final guard. -/
theorem pop_cost (B : Buffer A s test d c) (u : ℕ)
    (guard : ∀ h < c.1.2.size, (Cost.Seek.guard test d c.1.1 c.1.2 h).2 ≤ u) :
    let z := Cost.Seek.pop test d c
    z.2 ≤ (z.1.1.2 - c.2 + 1) * (u+20) := by
  obtain ⟨⟨x,a⟩,i⟩ := c
  obtain ⟨j,_,_,out,cost⟩ := Cost.Seek.pop_spec test d x a B.inside
  dsimp only
  have le := cost u guard
  refine le.trans ?_
  rw [out,Nat.succ_mul]
  have mono := Nat.mul_le_mul_left (j-i) (show u+9 ≤ u+20 by omega)
  dsimp only
  split
  · have := Nat.mul_le_mul_right (u+20) (show j-i ≤ j+1-i by omega)
    omega
  omega

end Buffer
end GMP.Search.Ordered
