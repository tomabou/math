import FastLDMI.Fen.Step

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
variable {e : Stop X n} {r : Note (Fin m) K}
    {W P T : List (Entry X K n m)} {L : List X} {β : Fin m}
    {F : TF.Book X K n} {o : Entry X K n m}
    {g : Cell (Stop X n) (Fin m) K}

open Dag
variable [DecidableEq K] {C : Board (Fin m) K} {J U : Finset (Fin m)}
    {α : Fin m} {σ τ ω : Wave.State (Fin m)} {b : Stop X n → Bool}
    {A : Stop X n → Wave.Column (Fin m) K} {ρ : Fin m → K} {ξ : Stop X n → K}
    {v₀ : Stamp C J α β σ (A e) (b e) r τ a}


structure Base (s : Slots V) (q : V → ℤ) (ι : V → X) (π : X → V)
    (δ : Finset X) (L : List X) (β : Fin m) (f : Fin m → X → K)
    (F : TF.Book X K n) (W : List (Entry X K n m)) (Q : X → ℤ)
    (C : Board (Fin m) K) (J : Finset (Fin m)) (U : Finset (Fin m))
    (b : Stop X n → Bool) : Prop extends Frame δ ι π where
  index : W.map Prod.fst = Atoll.line n L
  once : L.Nodup
  external : ∀ j ∈ L, j ∉ δ
  ordered : ∀ i ∈ L, ∀ j ∈ L, L.idxOf i < L.idxOf j → s.height (π j) < s.height (π i)
  image : Atoll.Image δ L f F U b
  start : ∀ x : V → K, Printed C J β (Reef.init β U) (TF.row f (fill δ π x))
  shown : ∀ i, b (.inr i)
  prices : ∀ i, Q (ι i) = q i
  uniform : ∀ y ∈ deck true W, ∃ t, Basin.Scoped t Q (Atoll.rows β f F y)

variable {d₀ : Base s q ι π δ L β f F W Q C J U b}

namespace Base
include d₀

theorem unique : (W.map Prod.fst).Nodup := by
  rw [d₀.index];exact Atoll.nodup_line d₀.once

theorem touched (t : (e,r) ∈ W) : Stop.ok L e :=
  Atoll.mem_line.mp (d₀.index ▸ List.mem_map_of_mem (f:=Prod.fst) t)

theorem real (t : (e,r) ∈ W) (v : target π k p (e,r) = some i) :
    e = inr (ι i) ∧ ι i ∈ L ∧ r.regular ∧ i ≠ k ∧ i ≠ p := by
  obtain ⟨w,a,c,z,rfl,rfl⟩ := target_iff.mp v
  have h : z ∈ L := d₀.touched t
  rw [d₀.full z (d₀.external _ h)]
  exact ⟨rfl,h,w,a,c⟩

variable {eq : W = P ++ o :: T}
include eq
attribute [local instance high] instBEqOfDecidableEq

theorem split :
    (P.map Prod.fst).Nodup ∧ o.1 ∉ P.map Prod.fst ∧ o.1 ∉ T.map Prod.fst ∧
    Stop.rank L o.1 = P.length ∧ (∀ x ∈ T.map Prod.fst, Stop.rank L o.1 < Stop.rank L x) := by
  have l : Atoll.line n L = P.map Prod.fst ++ o.1 :: T.map Prod.fst := by
    rw [←d₀.index,eq,List.map_append,List.map_cons]
  have n := Atoll.nodup_line (n:=n) d₀.once
  rw [l] at n
  obtain ⟨d₁,m,g⟩ := List.nodup_append.mp n
  have j : o.1 ∉ P.map Prod.fst := fun u => g _ u _ (.head _) rfl
  refine ⟨d₁,j,(List.nodup_cons.mp m).1,?_,?_⟩
  · rw [←Atoll.idx_line,l,List.idxOf_append_of_notMem j];simp
  intro x m'
  have x' : x ∉ P.map Prod.fst := fun u => g _ u _ (.tail _ m') rfl
  have n := (List.nodup_cons.mp m).1
  have a : o.1 ≠ x := fun e => n (e.symm ▸ m')
  rw [←Atoll.idx_line,←Atoll.idx_line,l,List.idxOf_append_of_notMem j,
    List.idxOf_append_of_notMem x']
  simp [List.idxOf_cons,a,a.symm]
end Base


end
end FastLDMI.Fen
