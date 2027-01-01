import FastLDMI.Arms.DNS.Index
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Implications shared by the high- and low-degree tests

Only the two numeric fields of a gauge are resource bounds. Its
space, candidate family and admissibility test are proof parameters.
-/

structure Gauge (V : Type) where
  space : Finset V
  accept : Finset V → Prop
  eligible : V → Prop
  cap : ℕ
  cost : ℕ

structure Pin (V : Type) where
  role : Option V
  need : List V

variable {G : Gauge V} {P Q : Pin V} {l r : List V}
    {p q : Option V} {T : Seg V}


def Gauge.forces (G : Gauge V) (i j : V) : Prop :=
  ∀ u, G.accept u → i ∈ u → j ∈ u

def Gauge.excluded (G : Gauge V) (i : V) : Prop :=
  ∀ u, G.accept u → i ∉ u

def Gauge.together (G : Gauge V) (l : List V) : Prop :=
  ∀ i ∈ l, ∀ j ∈ l, G.forces i j

def Gauge.coupled (G : Gauge V) (l r : List V) : Prop :=
  ∀ i ∈ l, ∀ j ∈ r, G.forces i j ∧ G.forces j i

def Gauge.closed (G : Gauge V) (l : List V) : Prop :=
  ∀ i ∈ l, G.excluded i

def Gauge.allowed (G : Gauge V) (l : List V) (p : Option V) :=
  ∀ i, p = some i → i ∈ l ∧ G.eligible i

def Gauge.tasks (G : Gauge V) (i : V) (l : List V) :=
  ∀ j ∈ l, j ∈ G.space ∧ G.forces i j

namespace Gauge
omit [DecidableEq V]

theorem forces.refl (G : Gauge V) (i : V) : G.forces i i := fun _ _ h => h

theorem forces.trans (a : G.forces i j) (b : G.forces j x) : G.forces i x :=
  fun u e m => b u e (a u e m)

theorem forces.excluded (a : G.forces i j) (b : G.excluded j) : G.excluded i :=
  fun u e m => b u e (a u e m)

theorem excluded.forces (a : G.excluded i) (j : V) : G.forces i j :=
  fun u e m => (a u e m).elim

theorem closed.together (a : G.closed l) : G.together l :=
  fun _ h j _ => (a _ h).forces j

theorem together.close (u : G.together l) (x : i ∈ l) (a : G.excluded i) :
    G.closed l := fun _ h => (u _ h _ x).excluded a

theorem together.join (u : G.together l) (v : G.together r) (w : G.coupled l r) :
    G.together (l ++ r) := by
  intro i x j y
  rcases List.mem_append.mp x with a|a <;> rcases List.mem_append.mp y with b|b
  · exact u _ a _ b
  · exact (w _ a _ b).1
  · exact (w _ b _ a).2
  exact v _ a _ b

theorem coupled.symm (a : G.coupled l r) : G.coupled r l :=
  fun i x j y => (a j y i x).symm

theorem together.link (u : G.together l) (v : G.together r)
    (a : i ∈ l) (b : j ∈ r) (f : G.forces i j) (g : G.forces j i) : G.coupled l r :=
  fun _ x _ y => ⟨((u _ x _ a).trans f).trans (v _ b _ y),
    ((v _ y _ b).trans g).trans (u _ a _ x)⟩

theorem tasks.relay (g : G.tasks i l) (p : G.forces j i) : G.tasks j l :=
  fun x q => ⟨(g x q).1,p.trans (g x q).2⟩

theorem tasks.append (g : G.tasks i l) (p : G.tasks i r) : G.tasks i (l ++ r) :=
  fun x q => (List.mem_append.mp q).elim (g x) (p x)

end Gauge

def ray (B : Matrix V V K) : Option V → V → K
  | none => 0
  | some i => B i

def Projects (s : Finset V) (l : List V) (f g : V → K) : Prop :=
  ∃ c : K, ∀ j ∈ s, j ∉ l → f j = c * g j

omit [DecidableEq V] in
theorem Projects.refl (s : Finset V) (l : List V) (f : V → K) : Projects s l f f :=
  ⟨1,by simp⟩

omit [DecidableEq V] in
theorem Projects.empty (s : Finset V) (l : List V) (f : V → K) : Projects s l 0 f :=
  ⟨0,by simp⟩

omit [DecidableEq V] in
theorem Projects.weaken {f g : V → K} (u : Projects s l f g)
    (h : ∀ x ∈ l, x ∈ r) : Projects s r f g := by
  obtain ⟨c,w⟩ := u
  exact ⟨c,fun x a m => w x a (fun y => m (h x y))⟩

omit [DecidableEq V] in
theorem Projects.trans {f g h : V → K} (u : Projects s l f g) (v : Projects s l g h) :
    Projects s l f h := by
  obtain ⟨c,w⟩ := u
  obtain ⟨d,q⟩ := v
  exact ⟨c*d,fun x a m => by rw [w x a m,q x a m,mul_assoc]⟩

end FastLDMI.Arms.DNS
