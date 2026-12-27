import BDCollection

/-!
# Priority descent on the support of a test

A smaller support can lose available local patterns, but cannot gain new
ones at a fixed numerical center. Thus a test whose degree is bounded
by every available degree can be replaced using a pattern of least
available degree. The new test still has the required degree bound.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank

variable {d n : ℕ} {F : Type} [Field F]

/-- The collection guarantee on every sufficiently large subset, with
indices understood in the ambient ordered set of vertices. -/
theorem collectionOn (U : Profile d) (base : ℕ) :
    ∃ (s : Budget d) (L : ℕ), ∀ {F : Type} [Field F] [Infinite F] {n : ℕ},
      ∀ (D : Data d n F) (S : Finset (Fin n)), L ≤ S.card →
        ∃ (k h : ℕ) (i : Inc k n), 0 < k ∧ (∀ a, i a ∈ S) ∧
          base ≤ h ∧ Adequate U s h (pull D i) := by
  obtain ⟨s,L,cover⟩ := collection U base
  refine ⟨s,L,?_⟩
  intro F _ _ n D S big
  let j : Inc S.card n := S.orderEmbOfFin rfl
  obtain ⟨k,h,i,pos,_,hb,_,ok⟩ := cover big (pull D j)
  exact ⟨k,h,i.trans j,pos,fun a => S.orderEmbOfFin_mem rfl (i a),hb,ok⟩

def Available (D : Data d n F) (U : Profile d) (s : Budget d)
    (base : ℕ) (S : Finset (Fin n)) (h : ℕ) : Prop :=
  ∃ (k : ℕ) (i : Inc k n), 0 < k ∧ (∀ a, i a ∈ S) ∧
    base ≤ h ∧ Adequate U s h (pull D i)

def Eligible (D : Data d n F) (U : Profile d) (s : Budget d)
    (base : ℕ) (P : Finset (Fin n) → ℕ → Prop) (S : Finset (Fin n)) : Prop :=
  ∃ e, P S e ∧ ∀ h, Available D U s base S h → e ≤ h

theorem Available.mono {D : Data d n F} {U : Profile d} {s : Budget d}
    {base h : ℕ} {T S : Finset (Fin n)}
    (a : Available D U s base T h) (inc : T ⊆ S) : Available D U s base S h := by
  obtain ⟨k,i,hk,mem,hb,ok⟩ := a
  exact ⟨k,i,hk,fun x => inc (mem x),hb,ok⟩

/-- The degree condition that must survive a strict support shrink. -/
theorem descent (D : Data d n F) (U : Profile d) (s : Budget d) (base L : ℕ)
    (P : Finset (Fin n) → ℕ → Prop)
    (large : ∀ S : Finset (Fin n), L ≤ S.card →
      ∃ (k h : ℕ) (i : Inc k n), 0 < k ∧ (∀ a, i a ∈ S) ∧
        base ≤ h ∧ Adequate U s h (pull D i))
    (shrink : ∀ S e, P S e → ∀ k h (i : Inc k n),
      0 < k → (∀ a, i a ∈ S) → base ≤ h → Adequate U s h (pull D i) →
      e ≤ h → ∃ T : Finset (Fin n), T ⊂ S ∧ ∃ b ≤ h, P T b)
    (alive : P Finset.univ base) :
    ∃ T : Finset (Fin n), T.card < L ∧ ∃ e, P T e := by
  classical
  have initial : Eligible D U s base P Finset.univ := by
    refine ⟨base,alive,?_⟩
    rintro h ⟨k,i,_,_,ge,_⟩
    exact ge
  have ex : ∃ m : ℕ, ∃ S : Finset (Fin n), S.card = m ∧ Eligible D U s base P S :=
    ⟨_,Finset.univ,rfl,initial⟩
  obtain ⟨S,size,e,live,low⟩ := Nat.find_spec ex
  by_cases small : S.card < L
  · exact ⟨S,small,e,live⟩
  have avail : ∃ h, Available D U s base S h := by
    obtain ⟨k,h,i,pos,mem,ge,ok⟩ := large S (le_of_not_gt small)
    exact ⟨h,k,i,pos,mem,ge,ok⟩
  have least := Nat.find_spec avail
  have le := low _ least
  obtain ⟨k,i,pos,mem,ge,ok⟩ := least
  obtain ⟨T,strict,b,lb,live'⟩ := shrink S e live k _ i pos mem ge ok le
  have next : Eligible D U s base P T := by
    refine ⟨b,live',?_⟩
    intro h ha
    exact lb.trans (Nat.find_min' avail (ha.mono strict.1))
  have drop : T.card < Nat.find ex := (Finset.card_lt_card strict).trans_eq size
  exact (Nat.find_min ex drop ⟨T,rfl,next⟩).elim

end BoundedRank
