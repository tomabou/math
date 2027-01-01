import FastLDMI.Repair.Chart

/-!
# A layer of an ordinary forest during traversal

A change of layer reads a single branch and its references. No
cross-branch contact table is read in the upward enumeration of
the instructions. The matrix in the invariant is a semantic witness.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Unroll
open Polar Arbor Bundle
noncomputable section

structure Stripe (V K : Type) where
  m : V → V
  q : V → ℤ
  nodes : V → Twig V K

structure Event (V K : Type) where
  scope : Finset V
  hub : V
  row : V → K
  len : ℤ
  low : Bed V K

variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U]
  {P Q : Input V K} {D : Finset V} {C R : V → Prop}
  {x y : Stripe V K} {B : Store V K} {i j h : V} {L M : Matrix V V K}
  {q r : V → ℤ} {s : Event V K} {e : U → V}

def stripe (x : Store V K) : Stripe V K := ⟨x.m,x.q,x.nodes⟩
def group (x : Stripe V K) (i : V) : V → Prop := fun j => x.m j = x.m i

def Best (P : Input V K) (C : V → Prop) (D : Finset V) (q : V → ℤ) (L : Matrix V V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    (P.reserve e q L).Attains (partOf e D)

structure Valid (P : Input V K) (D : Finset V) (x : Stripe V K) (L : Matrix V V K) : Prop where
  fixed : ∀ i, x.m (x.m i) = x.m i
  block : LocalTo x.m L
  real : ∀ i, Real P (group x i) (x.m i) x.q L (x.nodes (x.m i))
  best : ∀ i, Best P (group x i) D x.q L

omit [Fintype V] [DecidableEq V] [Field K] in
@[simp] theorem group_self (x : Stripe V K) (i : V) : group x i i := rfl

omit [Fintype V] [DecidableEq V] [Field K] in
theorem group_full (x : Stripe V K) (i : V) : group x i = region All x.m (x.m i) := by
  ext; simp [group,region,All]

omit [Fintype V] in
theorem reserve_same (a : Agrees C q r L M) (b : Span C e) (P : Input V K) :
    P.reserve e r M = P.reserve e q L := by
  have t : P.toll r ∘ e = P.toll q ∘ e := funext fun i => by
    simp [Input.toll,a.1 _ (b.mem i)]
  rw [Input.reserve,Input.reserve,t,a.tile b]

omit [Fintype V] in
theorem Best.congr (b : Best P C D q L) (e : R = C) (a : Agrees C q r L M) :
    Best P R D r M := by
  subst R
  intro U _ _ f s
  rw [reserve_same a s]; exact b s

omit [Fintype V] in
theorem Best.on (a : Best P C D q L) (s : Span C e) :
    (P.reserve e q L).Attains (partOf e D) := a s

theorem below {b : Bed V K} (u : Surface P C b M) (p : Alt P.mat)
    (s : Span C e) (m : (P.reserve e b.q M).Attains (partOf e D)) (v : C i) :
    Best P (region C b.m (b.m i)) D b.q M := by
  obtain ⟨j,rfl⟩ := s.fill _ v
  intro W _ _ f t
  exact across t (u.child s (name (b.m ∘ e) j)) ((u.faces _ v).reserve_safe t p)
    (u.descend s p m _)

theorem initial (a : PivotAt P Q B.q D) (u : Forest P All B L) : Valid P D (stripe B) L := by
  refine ⟨fun i => u.fixed i trivial,fun {_ _} n => u.block _ _ trivial trivial n,?_,?_⟩
  · intro i; rw [group_full]; exact u.stored i trivial
  intro i; rw [group_full]
  exact below u.toSurface a.old (Span.all V) (a.attained u.toSurface) trivial

theorem Valid.unit (u : Valid P D x L) (b : Alt P.mat) : IsUnit L.det := by
  apply u.block.unit
  intro i
  by_cases t : ∃ j, x.m j = i
  · obtain ⟨j,rfl⟩ := t
    exact ((u.real j).face b).unit (Span.subtype _)
  rw [unit_iff]
  exact fun _ _ => funext fun j => (t ⟨j.val,j.property⟩).elim

end
end FastLDMI.Unroll
