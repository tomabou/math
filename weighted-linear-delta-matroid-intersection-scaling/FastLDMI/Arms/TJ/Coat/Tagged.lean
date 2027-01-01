import FastLDMI.Arms.TJ.Coat.Impulse

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Coat

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {G : TF.Book V K n} {u : ℕ → Bool} {Y : Shield.Pins V}
open Shield

variable {l : List V}

structure Tagged (D : Finset V) (m : V → V) (A : Site V K)
    (F : TF.Book V K n) (l : List V) (Y : Pins V) : Prop where
  marked : ∀ i, i ∈ Y.mask ↔ i ∈ l ∧ exposed D m A i
  slot : ∀ p : Fin n, ∀ i, Y.owner p.val = some i ↔ i ∈ Y.mask ∧ F.starts (Star.unitVec K i) p
  label : ∀ i ∈ Y.mask, ∀ p : Fin n, F.starts (Star.unitVec K i) p → Y.label i = some p.val

def blankPins (V : Type) : Pins V := ⟨∅,fun _ => none,fun _ => none⟩

def register (Y : Pins V) (i : V) (p : ℕ) : Pins V :=
  ⟨insert i Y.mask,Function.update Y.label i (some p),Function.update Y.owner p (some i)⟩

theorem starts_unique (a : F.starts r p) {q : Fin n} (b : F.starts r q) : p = q := by
  rcases lt_trichotomy p q with y|y|y
  · exact (a.2 (b.1 _ y)).elim
  · exact y
  exact (b.2 (a.1 _ y)).elim

theorem Tagged.ignore (t : Tagged D m A F l Y) (u : ¬ exposed D m A i) :
    Tagged D m A F (i::l) Y := by
  refine ⟨?_,t.slot,t.label⟩
  intro j
  by_cases e : j = i
  · subst j; simp [t.marked,u]
  simp [t.marked,e]

theorem Tagged.add (t : Tagged D m A F l Y) (v : F.Rule h B A)
    (q : Sparse h B A.zone D m) (w : exposed D m A i) (s : F.starts (Star.unitVec K i) p) :
    Tagged D m A F (i::l) (register Y i p.val) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    by_cases e : j = i
    · subst j;simp [register,w]
    simp [register,e,t.marked]
  · intro k j
    by_cases b : k = p
    · subst k
      rw [register]
      dsimp only
      rw [Function.update_self,Option.some.injEq]
      exact ⟨fun y => y ▸ ⟨mem_insert_self _ _,s⟩,
        fun y => anchor_unique v q w s y.2⟩
    dsimp only [register]
    rw [Function.update_of_ne (mt Fin.ext b),t.slot,mem_insert]
    refine ⟨fun h => ⟨.inr h.1,h.2⟩,?_⟩
    rintro ⟨rfl|y,e⟩
    · exact (b (starts_unique e s)).elim
    exact ⟨y,e⟩
  intro j a k f
  dsimp only [register]
  by_cases b : j = i
  · subst j;rw [Function.update_self,starts_unique f s]
  rw [Function.update_of_ne b]
  exact t.label j ((mem_insert.mp a).resolve_left b) k f

theorem Tagged.finish (t : Tagged D m A F (Coordinates.order d A.zone) Y) :
    Assigned D m A F Y := by
  refine ⟨?_,t.slot,t.label⟩
  intro i
  rw [t.marked,Coordinates.mem_order]
  exact ⟨And.right,fun e => ⟨e.1,e⟩⟩

end Coat

end
end FastLDMI.Arms.TJ
