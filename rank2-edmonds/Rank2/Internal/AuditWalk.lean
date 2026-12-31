import Rank2.Internal.AuditCross

/-! A trail back to the root, following only explicit parent pointers.
Certificate reachability yields a bound for every such chain. We store
the traversed prefix in an array, with the last index and endpoint
separately available. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Grow
open Expose.Play Internal Internal.Cut
open scoped Classical

abbrev Route (m : ℕ) := Fin (m+1) → Fin m

variable {m n f : ℕ} {X Y A : Set (Fin m)} {p : Parent m} {v t x r : Fin m}
    {w : Route m}

def back (p : Parent m) (u v : Fin m) := Graph (arcs p) v u

theorem chain_aux (hr : Reaches X {r} (Graph (arcs p))) (ha : A ⊆ X)
    (hu : r ∈ A) (hA : ∀ i ∈ A, ∃ k ≤ n, Expose.Play.Trail (back p) X i r k)
    (d : ℕ) (hd : m ≤ A.ncard+d) (hd' : d+n ≤ m) (ht : t ∈ X) :
    ∃ k ≤ m, Expose.Play.Trail (back p) X t r k := by
  induction d generalizing A n with
  | zero =>
    have he := Set.eq_of_subset_of_ncard_le ha ((show X.ncard ≤ m by
      simpa using Set.ncard_le_card X).trans (by simpa using hd))
    obtain ⟨k,hk,h⟩ := hA _ (he.symm ▸ ht)
    exact ⟨k,by omega,h⟩
  | succ d ih =>
    by_cases he : A = X
    · obtain ⟨k,hk,h⟩ := hA _ (he.symm ▸ ht)
      exact ⟨k,by omega,h⟩
    obtain ⟨u,h1,v,h2,h3⟩ := hr A ha (Set.singleton_subset_iff.mpr hu) he
    apply ih (A := insert v A) (n := n+1) (Set.insert_subset h2.1 ha) (.inr hu) _ _ (by omega)
    · rintro i (h|h)
      · obtain ⟨k,hk,hp⟩ := hA _ h1
        rw [h]
        exact ⟨k+1,Nat.succ_le_succ hk,.step h2.1 h3 hp⟩
      obtain ⟨k,hk,hp⟩ := hA _ h
      exact ⟨k,by omega,hp⟩
    · rw [Set.ncard_insert_of_notMem h2.2]
      omega

theorem chain (hr : Reaches X {r} (Graph (arcs p))) (hx : r ∈ X) (ht : t ∈ X) :
    ∃ k ≤ m, Expose.Play.Trail (back p) X t r k := by
  apply chain_aux (n := 0) hr (Set.singleton_subset_iff.mpr hx) rfl _ m
    (Nat.le_add_left ..) le_rfl ht
  rintro i (rfl : i = r)
  exact ⟨0,le_rfl,.here _ hx⟩

theorem consume (h : Expose.Play.Trail (back p) X v r f) (hne : v ≠ r) :
    ∃ k, f = k + 1 ∧ Expose.Play.Trail (back p) X (p v) r k := by
  cases h with
  | here => exact (hne rfl).elim
  | step _ he hu =>
    rw [((arc_iff ..).mp he).1]
    exact ⟨_,rfl,hu⟩

structure Path (p : Parent m) (Y : Set (Fin m)) (t v : Fin m) (n : ℕ) (w : Route m) : Prop where
  first : w 0 = t
  last : ∀ i, i.val = n → w i = v
  inside : ∀ i, i.val ≤ n → w i ∈ Y
  edge : ∀ i : Fin m, i.val < n → back p (w i.castSucc) (w i.succ)

theorem Path.initial (p : Parent m) (ht : t ∈ Y) : Path p Y t t 0 (fun _ => t) :=
  ⟨rfl,fun _ _ => rfl,fun _ _ => ht,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Path.next (hp : Path p Y t v n w) (hn : n < m) (he : back p v (p v))
    (hy : p v ∈ Y) :
    Path p Y t (p v) (n+1) (Function.update w (⟨n,hn⟩ : Fin m).succ (p v)) := by
  let i : Fin m := ⟨n,hn⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)),hp.first]
  · intro j hj
    rw [show j = i.succ by exact Fin.ext hj,Function.update_self]
  · intro j hj
    by_cases he : j = i.succ
    · rwa [he,Function.update_self]
    rw [Function.update_of_ne he]
    have hne : j.val ≠ n + 1 := fun e => he (Fin.ext e)
    exact hp.inside j (by omega)
  intro j hj
  have hs : j.castSucc ≠ i.succ := fun e => by
    have h : j.val = n+1 := congrArg Fin.val e
    omega
  rw [Function.update_of_ne hs]
  by_cases h : j = i
  · rwa [h,Function.update_self,hp.last _ rfl]
  have hne : j.val ≠ n := fun e => h (Fin.ext e)
  rw [Function.update_of_ne (show j.succ ≠ i.succ from fun e => h (Fin.succ_injective _ e))]
  exact hp.edge _ (by omega)

end Rank2.Audit.Grow
