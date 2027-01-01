import FastLDMI.Tier.Trial.Descend

/-!
# One ticket per open branch

The mandatory axes of a trial comprise the second slot of its own event
and both changed slots of every strict descendant. Its own upper slot
is always omitted. Neither slot of an unrelated event is included.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}

variable {L₀ : Finset V} {A : Polar.Change (Fin m) K}
  {E₀ : Finset (Fin (k+k))} {G₀ G₁ : Square K m k}
  {i₀ j₀ : Fin k}


def descendants (F : Jobs V K k) (i : Fin k) :=
  touched F (F i).item.scope i.val

def ticket (F : Jobs V K k) (i : Fin k) :=
  descendants F i ∪ {right i}

def nested (e : V ≃ Fin m) (F : Jobs V K k) (i : Fin k) :=
  motion e (F i) * subchain e F (F i).item.scope i.val i.isLt.le

def tested (e : V ≃ Fin m) (F : Jobs V K k) (i : Fin k) (Z : Square K m k) :=
  slide (-(subcore (Trial.region e (F i)) Z)) * nested e F i

def Ordered (F : Jobs V K k) :=
  ∀ i j, i < j → Uniform (F i) (F j)

section

omit [Fintype V] [Field K]
theorem subset (F : Jobs V K k) (i : Fin k) : descendants F i ⊆ mandatory F k := by
  intro j h
  obtain ⟨u,_,g⟩ := mem_biUnion.mp (touched_subset F (F i).item.scope i.val h)
  exact mem_biUnion.mpr ⟨u,by rw [Stream.set_all]; exact mem_univ _,g⟩

theorem excludes (F : Jobs V K k) (i : Fin k) :
    left i ∉ descendants F i ∧ right i ∉ descendants F i := by
  have z (a : Fin (k+k)) (u : a ∈ descendants F i) : a ≠ left i ∧ a ≠ right i := by
    obtain ⟨j,t,_,q⟩ := (touched_iff ..).mp u
    obtain ⟨b,c,d,g⟩ := apart (show j < i from t)
    rcases activeAt_cases _ _ q with rfl|rfl
    · exact ⟨b,c⟩
    exact ⟨d,g⟩
  exact ⟨fun h => (z _ h).1 rfl,fun h => (z _ h).2 rfl⟩

theorem left_out (F : Jobs V K k) (i : Fin k) : left i ∉ ticket F i := by
  simp [ticket,split_slots,(excludes F i).1]

theorem right_in (F : Jobs V K k) (i : Fin k) : right i ∈ ticket F i := by
  simp [ticket]

end

theorem reserved (e : V ≃ Fin m) (r : Axis V) (F : Jobs V K k) (i : Fin k)
    (a : Good (F i)) :
    Reserve (applyList (trim (Trial.region e (F i)) G₀) (slice r e F i))
      {right i} i.val := by
  intro j h
  obtain ⟨b,c,d,g⟩ := apart (show j < i from h)
  exact ⟨by simpa using c,by simpa using g,
    tick_free r e a (trim_zero _ _ _) b c,tick_free r e a (trim_zero _ _ _) d g⟩

theorem launch (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) (i : Fin k)
    (a : ∀ j, Good (F j)) (l : Ordered F)
    (v : Alt G₀) (u : Reserve G₀ ∅ (i.val+1)) :
    ∃ X, Shadow (Trial.region e (F i)) (ticket F i)
      (applyList G₀ (body r e F (i.val+1) i.isLt)) X
      (turn K {e (F i).item.hub} * tested e F i G₀) := by
  obtain ⟨_,_,p,q⟩ := u i (Nat.lt_succ_self _)
  have y := start r e (a i) v p q (Ne.symm (split_slots i i))
  have z : ∀ j : Fin k, j.val < i.val → Respect (F i).item.scope (F j) :=
    fun j d h g => l j i d h _ g (a j).hub
  have t := transfer r e F (F i).item.scope a i.val i.isLt.le z
    (result_alt v (slice r e F i)) (reserve_ignore (a i) r e u)
    (reserved e r F i (a i)) y
  rw [body,Pending.apply_append,tested,nested,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact t

theorem preceding (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) (i : Fin k)
    (a : ∀ j, Good (F j)) (D : ℕ → Square K m k → Prop)
    (step : ∀ (j : Fin k) {G₀ : Square K m k}, D (j.val+1) G₀ → D j.val (applyList G₀ (slice r e F j)))
    (j : ℕ) (h : j ≤ k) (n : i.val < j)
    (g : D j G₀) (v : Alt G₀) (u : Reserve G₀ ∅ j) :
    ∃ Z, D (i.val+1) Z ∧ Alt Z ∧ Reserve Z ∅ (i.val+1) ∧
      applyList G₀ (body r e F j h) = applyList Z (body r e F (i.val+1) i.isLt) := by
  induction j generalizing G₀ with
  | zero => omega
  | succ j ih =>
    by_cases t : i.val = j
    · subst j
      exact ⟨G₀,g,v,u,rfl⟩
    let y : Fin k := ⟨j,h⟩
    rw [body,Pending.apply_append]
    exact ih (Nat.le_of_succ_le h) (by omega)
      (step y g) (result_alt v (slice r e F y)) (reserve_ignore (a y) r e u)

end
end FastLDMI.Tier.Trial
