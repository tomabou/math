import Mathlib.Data.Nat.Find

/-! A shortest path in a connected prefix detects inconsistency on triangles or on a chordless cycle. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime


namespace Two

variable {V B : Type} {E : V → V → Prop} {S : V → Prop} {x : V → B} {a b c r : V}
    {v : ℕ → V} {n i j : ℕ}

def Apart (E : V → V → Prop) (a b : V) := a ≠ b ∧ ¬E a b

structure Road (E : V → V → Prop) (S : V → Prop) (v : ℕ → V) (n : ℕ) : Prop where
  inside : ∀ i ≤ n, S (v i)
  next : ∀ i < n, E (v i) (v (i+1))

def Linked (E : V → V → Prop) (S : V → Prop) (a b : V) :=
  ∃ n v, Road E S v n ∧ v 0 = a ∧ v n = b

theorem linked_self (E : V → V → Prop) (h : S a) : Linked E S a a :=
  ⟨0,fun _ => a,⟨fun _ _ => h,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,rfl,rfl⟩

theorem Linked.step (h : Linked E S a b) (e : E b c) (hc : S c) :
    Linked E S a c := by
  obtain ⟨n,v,hv,rfl,rfl⟩ := h
  refine ⟨n+1,fun i => if i = n+1 then c else v i,⟨?_,?_⟩,
    by simp,by simp⟩
  · intro i hi
    split
    · exact hc
    · exact hv.inside i (by omega)
  intro i hi
  rw [ite_eq_right (by omega)]
  by_cases he : i = n
  · subst i; simpa using e
  simpa [he] using hv.next i (by omega)

theorem Linked.prepend (h : Linked E S b c) (e : E a b) (ha : S a) :
    Linked E S a c := by
  obtain ⟨n,v,hv,rfl,rfl⟩ := h
  refine ⟨n+1,fun i => Nat.casesOn i a v,⟨?_,?_⟩,rfl,rfl⟩
  · rintro (_|i) hi
    · exact ha
    exact hv.inside i (by omega)
  rintro (_|i) hi
  · exact e
  exact hv.next i (by omega)

structure Clash (E : V → V → Prop) (S : V → Prop) (r : V) (x : V → B)
    (v : ℕ → V) (n : ℕ) : Prop extends Road E S v n where
  first : E r (v 0)
  last : E r (v n)
  ne : x (v 0) ≠ x (v n)

structure Minimal (E : V → V → Prop) (S : V → Prop) (r : V) (x : V → B)
    (v : ℕ → V) (n : ℕ) : Prop extends Clash E S r x v n where
  shortest : ∀ k w, Clash E S r x w k → n ≤ k

theorem shortest (h : Linked E S a b) (ea : E r a) (eb : E r b) (hn : x a ≠ x b) :
    ∃ n v, Minimal E S r x v n := by
  classical
  have hh : ∃ n, ∃ v, Clash E S r x v n := by
    obtain ⟨n,v,hv,rfl,rfl⟩ := h
    exact ⟨n,v,hv,ea,eb,hn⟩
  obtain ⟨v,hv⟩ := Nat.find_spec hh
  exact ⟨_,v,hv,fun k w hw => Nat.find_min' hh ⟨w,hw⟩⟩

namespace Minimal
variable (h : Minimal E S r x v n)
include h

theorem inner (hi : 0 < i) (hl : i < n) : ¬ E r (v i) := by
  intro e
  by_cases he : x (v 0) = x (v i)
  · have hn : x (v i) ≠ x (v n) := he ▸ h.ne
    have hh := h.shortest (n-i) (fun j => v (i+j)) ⟨⟨
      fun j hj => h.inside _ (by omega),fun j hj => h.next _ (by omega)⟩,
      e,by rw [Nat.add_sub_cancel' (Nat.le_of_lt hl)]; exact h.last,
      by rw [Nat.add_sub_cancel' (Nat.le_of_lt hl)]; exact hn⟩
    omega
  have hh := h.shortest i v
    ⟨⟨fun j hj => h.inside j (by omega),fun j hj => h.next _ (by omega)⟩,h.first,e,he⟩
  omega

theorem skip (hd : i+2 ≤ j) (hj : j ≤ n) : ¬ E (v i) (v j) := by
  intro e
  let k := n-(j-i-1)
  let w (t : ℕ) := if t ≤ i then v t else v (t+(j-i-1))
  have hw : w k = v n := by
    dsimp [w,k]
    rw [ite_eq_right (by omega),Nat.sub_add_cancel (by omega)]
  suffices Clash E S r x w k by
    have := h.shortest k w this
    unfold k at *
    omega
  refine ⟨⟨?_,?_⟩,by simpa [w] using h.first,hw.symm ▸ h.last,?_⟩
  · intro t ht
    dsimp [w]; unfold k at ht
    split <;> apply h.inside <;> omega
  · intro t ht
    dsimp [w]; unfold k at ht
    by_cases hu : t < i
    · rw [ite_eq_left (Nat.le_of_lt hu),ite_eq_left (show t+1 ≤ i by omega)]
      exact h.next t (by omega)
    by_cases hu' : t = i
    · subst t; rw [ite_eq_left le_rfl,ite_eq_right (by omega),show i+1+(j-i-1)=j by omega]
      exact e
    rw [ite_eq_right (by omega),ite_eq_right (by omega),
      show t+1+(j-i-1)=t+(j-i-1)+1 by omega]
    exact h.next _ (by omega)
  rw [hw]; simpa [w] using h.ne

theorem apart (hd : i+2 ≤ j) (hj : j ≤ n) : Apart E (v i) (v j) := by
  refine ⟨?_,h.skip hd hj⟩
  intro he
  by_cases hl : j < n
  · exact h.skip (show i+2 ≤ j+1 by omega) hl (he.symm ▸ h.next j hl)
  have hh : j = n := by omega
  subst j
  by_cases hi : i = 0
  · subst i; exact h.ne (congrArg x he)
  exact h.inner (by omega : 0 < i) (by omega) (he.symm ▸ h.last)

end Minimal

end Two

end Rank2.Prime
