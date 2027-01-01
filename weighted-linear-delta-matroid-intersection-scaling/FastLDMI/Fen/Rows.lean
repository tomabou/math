import FastLDMI.Fen.Price

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Fen
open Global.Finder Arms Polar Shoal
noncomputable section

variable {V X K : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Field K] {s : Slots V} {δ : Finset X} {ι : V → X} {π : X → V}
    {x y : V → K} {u v : X → K} {i j k p : V} {z : X} {Q : X → ℤ} {q : V → ℤ}
    {a n m l : ℕ}

open TJ
variable {d : Frame δ ι π} {q₀ : ∀ i, Q (ι i) = q i}
    {t : Finset X} {f : Fin m → X → K} {c : ℕ → ℤ}

open Wave Reef
abbrev Entry (X K : Type) (n m : ℕ) := Stop X n × Note (Fin m) K
variable {e : Stop X n} {r : Note (Fin m) K}
    {W P T : List (Entry X K n m)} {L : List X} {β : Fin m}
    {F : TF.Book X K n} {o : Entry X K n m}
    {g : Cell (Stop X n) (Fin m) K}


def address (π : X → V) (k p : V) : Stop X n → Option V
  | .inl _ => none
  | .inr z => if π z = k ∨ π z = p then none else some (π z)

def target (π : X → V) (k p : V) (y : Entry X K n m) :=
  if y.2.regular then address π k p y.1 else none

def note (π : X → V) (k p : V) (y : Entry X K n m) : Resin.Note V K :=
  ⟨target π k p y,y.2.root.val,y.2.coeff,y.2.jump⟩

def drops (π : X → V) (k p : V) (W : List (Entry X K n m)) :=
  W.map (note π k p)

theorem target_iff :
    target π k p (e,r) = some i ↔
      r.regular ∧ i ≠ k ∧ i ≠ p ∧ ∃ z, e = .inr z ∧ π z = i := by
  by_cases j : r.regular
  · cases e with
    | inl => simp [target,j,address]
    | inr z =>
      simp only [target,j,if_true,address]
      split <;> simp <;> grind
  simp [target,j]

theorem dropped :
    Resin.Has (drops π k p W) i ↔ ∃ u ∈ W, target π k p u = some i := by
  constructor
  · rintro ⟨e,t,y⟩
    obtain ⟨e,a,rfl⟩ := List.mem_map.mp t
    exact ⟨_,a,y⟩
  rintro ⟨e,t,y⟩
  exact ⟨note π k p e,List.mem_map_of_mem t,y⟩

def pause (δ : Finset X) (π : X → V) (β : Fin m) (f : Fin m → X → K) (F : TF.Book X K n)
    (W : List (Entry X K n m)) (x : V → K) :=
  Hush (Atoll.val β f F (fill δ π x)) (deck true W)

def data (s : Slots V) (q : V → ℤ) (ι : V → X) (π : X → V)
    (δ : Finset X) (L : List X) (β : Fin m) (f : Fin m → X → K)
    (F : TF.Book X K n) (W : List (Entry X K n m)) (c : ℕ → ℤ) : Resin.Layout V K :=
  ⟨s,q,cash δ π f,c,fun i => pause δ π β f F (W.take (n+L.idxOf (ι i))),
    fun i => pause δ π β f F (W.take (n+L.idxOf (ι i)+1))⟩

include d in
theorem tint (w : ∀ i, colored q (c i) (roots ι f i)) :
    Resin.tint (data s q ι π δ L β f F W c) := by
  intro x i z
  simp only [data,cash_eq (d:=d),shaded (w i)]
  split
  · exact fun _ => by assumption
  exact fun h => False.elim (h rfl)


end
end FastLDMI.Fen
