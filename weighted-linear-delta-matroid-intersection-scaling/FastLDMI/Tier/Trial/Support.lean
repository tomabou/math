import FastLDMI.Tier.Trial.Scope

/-! # Scope of the two turns, the linear map, the fan and the contacts -/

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


def active (C : Fin m → Prop) (E : Finset (Fin n)) : Fin m ⊕ Fin n → Prop :=
  Sum.elim C (· ∈ E)

def region (e : V ≃ Fin m) (s : Traverse.Entry V K) : Fin m → Prop :=
  fun i => e.symm i ∈ s.item.scope

def packet (e : V ≃ Fin m) (s : Traverse.Entry V K) (v : Batch.Frame V K) :=
  Tier.Emit.enlarged s.deck e s.item.hub (v.collect s.item.hub)

structure Local (C : Fin m → Prop) (s : Traverse.Entry V K) (e : V ≃ Fin m) : Prop where
  hub : C (e s.item.hub)
  linear : Confined C (Stream.linear e s)
  skew : Supported C (contact e s)
  origin : ∀ v, s.frame = some v → C (packet e s v).initial
  mixing : ∀ v, Confined C (packet e s v).linear
  storage : ∀ v, Supported C (packet e s v).skew

section
omit [Fintype V]

theorem localize (e : V ≃ Fin m) (g : Good s) : Local (Trial.region e s) s e := by
  have p (i : Fin m) : Tier.Emit.domain s.deck e s.item.hub i ↔ Trial.region e s i := by
    rw [Tier.Emit.domain_eq]; exact g.group _
  constructor
  · simp [Trial.region,g.hub]
  · intro i j h
    unfold Stream.linear fan at h
    by_cases u : i = e s.origin
    · subst i
      have a : Trial.region e s (e s.origin) := by simp [Trial.region,g.origin]
      refine ⟨a,?_⟩
      by_cases t : e s.origin = j
      · exact t ▸ a
      by_contra b
      exact h (by simp [Stream.base,g.localRow _ b,t])
    exact (h (by rw [updateRow_ne u])).elim
  · intro i j h
    by_contra d
    exact h (if_neg d)
  · intro v z
    obtain ⟨_,_,_,_,_,t⟩ := g.receipt _ z
    have r : Trial.region e s (e (v.collect s.item.hub).initial) := by
      rw [← p,Tier.Emit.domain_eq,Equiv.symm_apply_apply]
      exact t.linked.start
    exact r
  · intro v i j h
    rw [← p,← p]
    by_contra d
    exact h (if_neg d)
  · intro v i j h
    rw [← p,← p]
    by_contra d
    exact h (if_neg d)

theorem Local.widen (a : Local C s e) (b : ∀ i, C i → D i) : Local D s e :=
  ⟨b _ a.hub,a.linear.widen b,a.skew.widen b,
    fun _ g => b _ (a.origin _ g),fun v => (a.mixing v).widen b,
    fun v => (a.storage v).widen b⟩

end

theorem tied (K : Type) [Field K] (c : C i) (d : u ∈ E) :
    Supported (active C E) (tie K i u) := by
  intro a b h
  by_cases p : a = inl i ∧ b = inr u
  · rcases p with ⟨rfl,rfl⟩
    exact ⟨c,d⟩
  by_cases q : a = inr u ∧ b = inl i
  · rcases q with ⟨rfl,rfl⟩
    exact ⟨d,c⟩
  apply False.elim
  apply h
  simp [tie,spoke,vecMulVec_apply,Star.delta]
  split_ifs <;> simp <;> grind

theorem fresh_local (K : Type) [Field K] (c : C i) (d : u ∈ E) :
    Confined (active C E) (fresh K i u) := by
  intro a b h
  have y : active C E (inl i) := c
  have z : active C E (inr u) := d
  constructor
  · by_contra v
    have p : inl i ≠ a := fun h => v (h ▸ y)
    have q : inr u ≠ a := fun h => v (h ▸ z)
    exact h (by simp [fresh,vecMulVec_apply,Star.delta,p,q])
  by_contra v
  have p : inl i ≠ b := fun h => v (h ▸ y)
  have q : inr u ≠ b := fun h => v (h ▸ z)
  exact h (by simp [fresh,vecMulVec_apply,Star.delta,p,q])

theorem lifted (E : Finset (Fin n)) (p : Confined C L) :
    Confined (active C E) (act (Fin n) L) := by
  intro i j h
  cases i <;> cases j <;> simp [act,one_apply] at h
  exact p _ _ (by simpa [one_apply] using h)

theorem padded (E : Finset (Fin n)) (p : Supported C B) :
    Supported (active C E) (Frontier.pad (Fin n) B) := by
  intro i j h
  cases i <;> cases j <;> simp [Frontier.pad] at h
  exact p _ _ h

theorem separated (d : Separate C D) (f : Disjoint E T) :
    Separate (active C E) (active D T) := by
  rintro (i|i) u v
  · exact d i u v
  exact Finset.disjoint_left.mp f u v

end
end FastLDMI.Tier.Trial
