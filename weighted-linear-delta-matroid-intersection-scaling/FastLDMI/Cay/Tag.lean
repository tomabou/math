import FastLDMI.Cay.Lists

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Cay
open Fen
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
variable {e : Stop X n} {r : Note (Fin m) K}
    {W P T : List (Entry X K n m)} {L : List X} {β : Fin m}
    {F : TF.Book X K n} {o : Entry X K n m}
    {g : Cell (Stop X n) (Fin m) K}

open Dag
variable [DecidableEq K] {C : Board (Fin m) K} {J U : Finset (Fin m)}
    {α : Fin m} {σ τ ω : Wave.State (Fin m)} {b : Stop X n → Bool}
    {A : Stop X n → Wave.Column (Fin m) K} {ρ : Fin m → K} {ξ : Stop X n → K}
    {v₀ : Stamp C J α β σ (A e) (b e) r τ a}

variable {d₀ : Base s q ι π δ L β f F W Q C J U b}
    {eq : W = P ++ (e,r) :: T}
    {u₀ : Log C J α β A b (Reef.init β U) P σ l}
    {t₀ : target π k p (e,r) = some i}


def busy (π : X → V) (k p : V) (W : List (Entry X K n m)) (i : V) : Bool := by
  classical
  exact decide (Resin.Has (drops π k p W) i)

theorem is_busy : busy π k p W i ↔ Resin.Has (drops π k p W) i := by
  simp [busy]

def index (π : X → V) (h : V → Bool) : Option (Stop X n) → Option V
  | some (.inr i) => if h (π i) then some (π i) else none
  | _ => none

def name (π : X → V) (k p : V) (W : List (Entry X K n m)) (u : Cell (Stop X n) (Fin m) K) :=
  index π (busy π k p W) u.key

theorem marked (n : name π k p W g = some i) : Resin.Has (drops π k p W) i := by
  unfold name at n
  rcases e : g.key with _|(_|_) <;> rw [e,index] at n <;> try contradiction
  split at n
  · next u => exact Option.some.inj n ▸ is_busy.mp u
  contradiction

theorem same {A B : Type} {Z : List (A × B)} {a : A} {r w : B}
    (h : (Z.map Prod.fst).Nodup) (v : (a,r) ∈ Z) (t : (a,w) ∈ Z) : r = w := by
  induction Z with
  | nil => contradiction
  | cons y Z ih =>
    obtain ⟨n,p⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp v with rfl|V' <;> rcases List.mem_cons.mp t with m|m
    · exact (Prod.mk.inj m).2.symm
    · exact (n (List.mem_map.mpr ⟨_,m,rfl⟩)).elim
    · subst y;exact (n (List.mem_map.mpr ⟨_,V',rfl⟩)).elim
    exact ih p V' m

include d₀ in
theorem at_event (v : (e,r) ∈ W) :
    index π (busy π k p W) (some e) = target π k p (e,r) := by
  cases e with
  | inl j => simp [index,target,address]
  | inr j =>
    have m : j ∈ L := d₀.touched v
    rw [index]
    split
    · next t =>
      obtain ⟨⟨e',r'⟩,n,y⟩ := dropped.mp (is_busy.mp t)
      have u := (d₀.real n y).1
      rw [d₀.full _ (d₀.external _ m)] at u
      subst e'
      rw [same d₀.unique v n];exact y.symm
    next t =>
      cases y : target π k p (inr j,r) with
      | none => rfl
      | some i =>
        obtain ⟨_,_,_,z,b,x⟩ := target_iff.mp y
        have : j = z := inr.inj b
        subst z;subst i
        exact (t (is_busy.mpr (dropped.mpr ⟨_,v,y⟩))).elim


end
end FastLDMI.Cay
