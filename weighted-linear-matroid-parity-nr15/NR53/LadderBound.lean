import NR53.LadderSchedule
import NR53.LadderPosted

/-! The minimal grants are nested. Every surviving active axis in the permitted set is an earlier principal coordinate. A disappearing part has only one old active coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge
variable {J H' : Type} [Fintype J] {T : Family F I J} {Y : Hubs T H'}
  {x y z : I → F}
namespace EndTime
open Wedge.Ladder
variable (h : EndTime g S B c p u t)
  {r : I → ℕ} {m n : ℕ} {P : Finset J} {q : Opening Y S} {f : H' → G}
variable {o : G → Prop} (rv : Reveals g.stage S Y f o)
  {a : G}
variable (d : Return (Y:=Y) g q f o)
variable {Z : I → Finset J}

section

def scope (g : Guide E) (S : Hubs C G) (r : I → ℕ) (n : ℕ) :=
  {j | S.ofAxis j ∈ groups S g.active r n ∧ (g.active j → r j < n)}

def grants (g : Guide E) (r : I → ℕ) (Z : I → Finset J) (n : ℕ) :=
  (univ.filter fun i => g.active i ∧ r i < n).biUnion Z

theorem grant_iff {e : J} :
    e ∈ grants g r Z n ↔ ∃ i, g.active i ∧ r i < n ∧ e ∈ Z i := by
  simp [grants,and_assoc]

theorem grants_suffice : sufficient g r Z n (grants g r Z n) :=
  fun i a l _ t => grant_iff.mpr ⟨i,a,l,t⟩

include d

theorem granted_one (s : Schedule g q f o r Z) (a : g.active i) (u : r i < n)
    {e : J} (l : e ∈ Z i) (b : j = Y.tip e ∨ j = Y.hub (Y.tag e)) :
    j ∈ scope g S r n := by
  have m : f (Y.tag e) = S.ofAxis i := ((s i a).distinct e l).1
  have v : S.ofAxis j = S.ofAxis i := by
    rcases b with rfl|rfl
    · exact (d.family.parent _).symm.trans m
    · rw [d.family.below,m]
  refine ⟨⟨i,a,u,v.symm⟩,fun t => ?_⟩
  by_cases c : o (S.ofAxis i)
  · have h := d.sole (i:=j) (by rwa [v]) t
    rw [v,d.sole c a] at h
    rwa [← h]
  obtain ⟨e',k,f₀,p,h⟩ := (s i a).surviving c
  rw [f₀,mem_singleton] at l
  subst e'
  have y : j = i ∨ j = k := by unfold Wedge.Ladder.Pair at p;grind
  rcases y with rfl|rfl
  · exact u
  have := (g.falls _).mpr t
  omega

theorem grants_valid (s : Schedule g q f o r Z) :
    Delayed.Allows Y (scope g S r n) (grants g r Z n) := by
  intro e p
  obtain ⟨i,a,u,l⟩ := grant_iff.mp p
  exact ⟨granted_one d s a u l (.inl rfl),granted_one d s a u l (.inr rfl)⟩

end

/-! No later coordinate can enter the projection through a permitted axis. Only the pivot of a disappearing part is added by the opening map. -/
section

def NarrowLift (q : Opening Y S) (o : G → Prop) :=
  ∀ i j, q.lift (axis F j) i ≠ 0 → i = j ∨ o (S.ofAxis j) ∧ S.ofAxis i = S.ofAxis j

include d in
theorem grant_bound (h' : NarrowLift q o) :
    Bound g.active r n (g.projected q) (scope g S r n) := by
  intro j a
  apply (initial_iff _).mpr
  intro i e
  have v : g.active i := by
    by_contra y
    exact e (by simp [Guide.projected,restrictAxes,y])
  have l : q.lift (axis F j) i ≠ 0 := by simpa [Guide.projected,restrictAxes,v] using e
  refine ⟨v,?_⟩
  rcases h' i j l with rfl|⟨u,w⟩
  · exact a.2 v
  obtain ⟨k,p,b,t⟩ := a.1
  have z := d.sole (i:=i) (by rwa [w]) v
  have z' := d.sole (i:=k) (by rwa [t]) p
  rw [w] at z
  rw [t] at z'
  rwa [← z,z']

theorem grant_exact [Fintype H'] {M : Table F H' I} {L : Posted F I}
    (h : EndTime g S B c p u t) (d : Return (Y:=Y) g q f o) (v : NarrowLift q o)
    (s : Schedule g q f o r Z) {A : Set I} (l : A ⊆ scope g S r n)
    (a : Delayed.Allows Y A (grants g r Z n)) (e : Delayed.Quiet Y M L A) :
    (Submodule.span F (L.v '' {i | L.used i})).map (g.projected q) =
      initialSpan F g.active r n :=
  (h.first_part d s grants_suffice).exact e a (fun i y => grant_bound d v i (l y))

end

end EndTime

end NR53.Skew.Hubs
