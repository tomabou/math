import FastLDMI.Crag.Correct

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Crag
open Global.Finder Arms Polar Gale Shoal Reef
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j k p : U} {x y : U → K} {z : V} {g : V → K} {q : U → ℤ} {S : Slots U}
    {s t d : Finset V} {A X Y : Site V K} {N β b n : ℕ}

variable {C : Context U V K} {L : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K}


abbrev Pull (V : Type) := Unit → Pulse (Finset V)
abbrev Stub (U V : Type) := Option U × Pull V

/-- The site interface. Each support is a delayed computation, available
only by running its own charged extraction procedure. -/
structure Folio (U V K : Type) where
  items : List (Stub U V)
  rods : List (Jet.Rod U K)
  fast : (V → K) → Pulse (List K × (ℕ → K))
  raw : (V → K) → Pulse (Option (Pull V))

def Match (b : ℕ) (e : Ink U V K) (r : Stub U V) :=
  r.1 = e.name ∧ (r.2 ()).Ensures (· = e.pick) b

def Answer (C : Context U V K) (A : Site V K) (g : V → K) (b : ℕ) :
    Option (Pull V) → Prop
  | .none => ¬sees C.hub C.form A.zone A.normal g
  | .some w => (w ()).Ensures (Best C.star C.arms C.hub C.form A g) b

structure Carries (C : Context U V K) (A : Site V K) (L : Ledger U V K)
    (T : Folio U V K) (c N b n : ℕ) : Prop extends Correct C A L where
  thin : (special L.entries).length ≤ c*b
  rods : T.rods = L.rods
  matching : List.Forall₂ (Match (c*b*N)) L.entries T.items
  quick : ∀ x, (T.fast (C.lift x)).Ensures (fun z =>
    z.1 = (special L.entries).map (act x) ∧ ∀ w ∈ L.rods, z.2 w.key = L.cash x w.key) (c*b)
  ask : ∀ g, TJ.blank (TJ.erased C.dummy C.mate A.zone) g →
    (T.raw g).Ensures (Answer C A g (c*b*N)) (c*n)

variable {T : Folio U V K} {c c' n' b' N' : ℕ}

theorem Answer.mono {e : Option (Pull V)} (h : Answer C A g b e) (w : b ≤ b') :
    Answer C A g b' e := by
  cases e with
  | none => exact h
  | some r => exact Pulse.Ensures.mono h w

theorem Carries.mono (h : Carries C A L T c N b n)
    (e : c ≤ c') (g : N ≤ N') (j : b ≤ b') (v : n ≤ n') :
    Carries C A L T c' N' b' n' := by
  have u := Nat.mul_le_mul e j
  have w := Nat.mul_le_mul u g
  exact ⟨h.toCorrect,h.thin.trans u,h.rods,h.matching.imp fun _ _ d =>
    ⟨d.1,d.2.mono w⟩,fun x => (h.quick x).mono u,fun x f =>
    ⟨(h.ask x f).1.mono w,(h.ask x f).2.trans (Nat.mul_le_mul e v)⟩⟩


end
end FastLDMI.Crag
