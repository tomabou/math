import Rank2.Forest.ExposureNet

/-! Bounded trails for the two simultaneous descents.
Vertices and edges are all fixed branch addresses. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


variable {A V : Set (Fin m)} {E F : Fin m → Fin m → Prop}

inductive Trail (E : Fin m → Fin m → Prop) (V : Set (Fin m)) :
    Fin m → Fin m → ℕ → Prop
  | here (a : Fin m) (h : a ∈ V) : Trail E V a a 0
  | step {a b c : Fin m} {n : ℕ} (h : a ∈ V) (e : E a b) (p : Trail E V b c n) :
    Trail E V a c (n+1)

namespace Trail

theorem inside (p : Trail E V x y n) : x ∈ V := by
  cases p with
  | here a h => exact h
  | step h => exact h

theorem mono (p : Trail E V x y n) (h : ∀ i j, E i j → F i j) : Trail F V x y n := by
  induction p with
  | here a ha => exact .here a ha
  | step ha he _ ih => exact .step ha (h _ _ he) ih

theorem append (p : Trail E V x y i) (q : Trail E V y t j) : Trail E V x t (i+j) := by
  induction p with
  | here => simpa using q
  | step h he _ ih => rw [Nat.succ_add]; exact .step h he (ih q)

theorem stop (p : Trail E V t r n) (ht : t ∉ X) :
    ∃ s k, k ≤ n ∧ Trail E Xᶜ t s k ∧ (s = r ∨ ∃ l ∈ X, E s l) := by
  induction p with
  | here a _ => exact ⟨a,0,le_rfl,.here _ ht,.inl rfl⟩
  | @step a b c n h he p ih =>
    by_cases hb : b ∈ X
    · exact ⟨a,0,Nat.zero_le _,.here _ ht,.inr ⟨b,hb,he⟩⟩
    obtain ⟨s,k,hk,hs,h⟩ := ih hb
    exact ⟨s,k+1,Nat.succ_le_succ hk,.step ht he hs,h⟩

end Trail

theorem Span.trail_aux (T : Span X) (hy : y ∈ X) (ha : A ⊆ X)
    (hp : ∀ u ∈ A, ∃ k ≤ n, Trail (Graph T.arcs) X u y k)
    (f : ℕ) (hf : m ≤ A.ncard+f) (hf' : f+n ≤ m) (hx : x ∈ X) :
    ∃ k ≤ m, Trail (Graph T.arcs) X x y k := by
  induction f generalizing A n with
  | zero =>
    have e := Set.eq_of_subset_of_ncard_le ha
      ((show X.ncard ≤ m by simpa using Set.ncard_le_card X).trans (by simpa using hf))
    obtain ⟨k,hk,p⟩ := hp x (by rwa [e])
    exact ⟨k,by omega,p⟩
  | succ f ih =>
    by_cases hn : A.Nonempty
    · by_cases e : A = X
      · obtain ⟨k,hk,p⟩ := hp x (by rwa [e])
        exact ⟨k,by omega,p⟩
      obtain ⟨u,hu,t,ht,he⟩ := T.linked.edge ha hn e
      apply ih (A := insert t A) (n := n+1) (Set.insert_subset ht.1 ha) _ _ (by omega)
      · intro v hv
        rcases Set.mem_insert_iff.mp hv with e|h
        · subst v
          obtain ⟨k,hk,p⟩ := hp u hu
          exact ⟨k+1,Nat.succ_le_succ hk,.step ht.1 (T.symm he) p⟩
        obtain ⟨k,hk,p⟩ := hp v h
        exact ⟨k,by omega,p⟩
      · rw [Set.ncard_insert_of_notMem ht.2]; omega
    have hn' : y ∉ A := fun h => hn ⟨y,h⟩
    apply ih (A := insert y A) (n := n+1) (Set.insert_subset hy ha) _ _ (by omega)
    · intro v hv
      rcases Set.mem_insert_iff.mp hv with e|h
      · subst v
        exact ⟨0,Nat.zero_le _,.here y hy⟩
      exact (hn ⟨v,h⟩).elim
    rw [Set.ncard_insert_of_notMem hn']; omega

theorem Span.trail (T : Span X) (hx : x ∈ X) (hy : y ∈ X) :
    ∃ k ≤ m, Trail (Graph T.arcs) X x y k :=
  T.trail_aux (A := ∅) (n := 0) hy (Set.empty_subset _) (by simp) m (by simp) (by simp) hx

end Rank2.Expose.Play

