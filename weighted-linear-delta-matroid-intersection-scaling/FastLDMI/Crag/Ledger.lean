import FastLDMI.Lagoon.Range

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Crag
open Global.Finder Arms Polar Gale Shoal Reef
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j k p : U} {x y : U → K} {z : V} {g : V → K} {q : U → ℤ} {S : Slots U}
    {s t d : Finset V} {A X Y : Site V K} {N β b n : ℕ}


/-- Proof parameters of a single invocation. The two index types distinguish
slots from the axes of the expanded problem. -/
structure Context (U V K : Type) where
  slots : Slots U
  price : U → ℤ
  blank : U
  pivot : U
  embed : U → V
  project : V → U
  dummy : Finset V
  mate : V → V
  hub : V → V
  form : Matrix V V K
  star : Finset V
  arms : List V

def Context.lift (C : Context U V K) (x : U → K) :=
  Fen.fill C.dummy C.project x

structure Ink (U V K : Type) where
  name : Option U
  vec : U → K
  pick : Finset V

def act (x : U → K) (e : Ink U V K) := x ⬝ᵥ e.vec

def occurs (Z : List (Ink U V K)) (i : U) := ∃ e ∈ Z, e.name = some i

def special (Z : List (Ink U V K)) := Z.filter (·.name.isNone)

structure Ledger (U V K : Type) where
  entries : List (Ink U V K)
  rods : List (Jet.Rod U K)
  roots : ℕ → U → K

def Ledger.cash (L : Ledger U V K) (x : U → K) (j : ℕ) := x ⬝ᵥ L.roots j

/-- Comparison with the final, globally numbered record. -/
structure Barrier (Z : List (Ink U V K)) (u : Record U K) (J : List U) : Prop where
  outside : ∀ i, occurs Z i → i ∉ J
  down : ∀ P e R, Z = P ++ e :: R → ∀ i, e.name = some i →
    ∀ x, Jet.through u i x → Hush (act x) P ∧ act x e = 0
  up : ∀ P e R, Z = P ++ e :: R → ∀ i, e.name = some i →
    ∀ x, Hush (act x) P → act x e = 0 → x i ≠ 0 → Jet.active u i

variable {C : Context U V K} {L : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K}

theorem occurs.mk (h : Z = P ++ e :: R) (m : e.name = some i) : occurs Z i :=
  ⟨_,by rw [h]; simp,m⟩

theorem occurs.cut (m : occurs Z i) : ∃ P e R, Z = P ++ e :: R ∧ e.name = some i := by
  obtain ⟨e,h,w⟩ := m
  obtain ⟨P,R,r⟩ := List.mem_iff_append.mp h
  exact ⟨P,e,R,r,w⟩


end
end FastLDMI.Crag
