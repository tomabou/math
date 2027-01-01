import FastLDMI.Arms.TF.Printed

/-! # Recursive terminal circuits

The runtime record contains a width and two closures. Only the leaf
and join rules of the preparation algorithm create records. A book
is denotational and is used exclusively in the proof.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

structure Engine (V K : Type) where
  width : ℕ
  eval : (V → K) → Measured (List K)
  fetch : ℕ → List V → ℕ → Prop

structure Entry (V K : Type) where
  pivot : V
  api : Engine V K

structure Cell (V : Type) where
  base : ℕ
  pivot : V

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}


def width : List (Entry V K) → ℕ
  | [] => 0
  | u :: us => u.api.width+1+width us

structure Good (E : Engine V K) (F : Book V K m) (c : ℕ) : Prop where
  size : E.width = m
  run : ∀ r, (E.eval r).result = List.ofFn (fun i => r ⬝ᵥ F.arm i)
  time : ∀ r, (E.eval r).time ≤ c*(m+1)
  exists_fetch : ∀ i : Fin m, ∃ s t, E.fetch i.val s t
  fetch_spec : ∀ i : Fin m, ∀ s t, E.fetch i.val s t →
    s.Nodup ∧ s.toFinset = F.pick i ∧ t ≤ c*(m+1)^2

structure AlignedEntry (h : V → V) (B : Matrix V V K)
    (c : ℕ) (u : Entry V K) (A : Site V K) : Prop where
  pivot : u.pivot = A.pivot
  legal : ∃ m, ∃ F : Book V K m, F.Rule h B A ∧ Good u.api F c

def Loaded (h : V → V) (B : Matrix V V K) (c : ℕ)
    (U : List (Entry V K)) (P : List (Site V K)) :=
  List.Forall₂ (AlignedEntry h B c) U P

theorem Good.mono (a : Good E F c) (b : c ≤ n) : Good E F n := by
  refine ⟨a.size,a.run,fun r => (a.time r).trans (Nat.mul_le_mul_right _ b),a.exists_fetch,
    fun i s t p => ?_⟩
  obtain ⟨x,y,z⟩ := a.fetch_spec i s t p
  exact ⟨x,y,z.trans (Nat.mul_le_mul_right _ b)⟩

theorem Loaded.width_eq {Q : List (Site V K)}
    (a : Loaded h B c U Q) (p : March h B s Q ∅) : width U = s.card := by
  induction a generalizing s with
  | nil => rw [p.last];rfl
  | cons j _ ih =>
    obtain ⟨t,_,rfl,k,z⟩ := p.step
    obtain ⟨m,F,r,g⟩ := j.legal
    rw [width,g.size,r.dim,card_union_of_disjoint k.disjoint,ih z]

end FastLDMI.Arms.TF
