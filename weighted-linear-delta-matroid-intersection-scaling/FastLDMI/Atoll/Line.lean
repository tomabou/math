import FastLDMI.Atoll.Verify

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Atoll
open Arms Polar Port Gale Coast Star
open Arms.Portal Shoal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}

open Dag Stop
variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K} {d₀ : I → Finset V}
    {M L₀ N₀ : List (Band I V K)} {e e' : Stop V n} {a a' w : Finset I}
    {C : Board I K} {X₀ : Band I V K} {i₀ j₁ : I}

open Wave Reef
variable {p₀ k₀ : I} {U J : Finset I} {T : List (I × I)}
    {z : Stop V n → Column I K} {b : Stop V n → Bool}
    {W : List (Stop V n × Note I K)} {Z : Footer I K}
    {c : Cell (Stop V n) I K} {o : Order I}
    {u₀ : I → V → K} {x₀ : Column I K}

variable [DecidableEq K]


section
variable {α β : Type} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β]

theorem idx_map {f : α → β} (h : Function.Injective f) (x : α) (u : List α) :
    (u.map f).idxOf (f x) = u.idxOf x := by
  induction u with
  | nil => rfl
  | cons a l ih =>
    by_cases e : a=x
    · subst a;simp
    simp [List.idxOf_cons,h.eq_iff,e,Ne.symm e,ih]

theorem idx_before {r t w : List α} (d : w.Nodup) {x : α} (j : w = r ++ x::t)
    {y : α} (m : w.idxOf y < w.idxOf x) : y ∈ r := by
  subst w
  have k : x ∉ r := fun o => (List.nodup_append.mp d).2.2 x o x (.head _) rfl
  by_contra a
  rw [List.idxOf_append_of_notMem k,List.idxOf_append_of_notMem a] at m
  simp at m
end

def line (n : ℕ) (l : List V) : List (Stop V n) :=
  (List.finRange n).map Sum.inl ++ l.map Sum.inr

omit [Fintype V]
theorem mem_line : e ∈ line n l ↔ ok l e := by
  cases e <;> simp [line,ok]

theorem nodup_line (h : l.Nodup) : (line n l).Nodup := by
  refine List.nodup_append.mpr
    ⟨(List.nodup_finRange _).map Sum.inl_injective,h.map Sum.inr_injective,?_⟩
  intro j w k u e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp w
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
  contradiction

attribute [local instance high] instBEqOfDecidableEq

theorem idx_line (e : Stop V n) (l : List V) : (line n l).idxOf e = rank l e := by
  cases e with
  | inl j =>
    unfold line
    rw [List.idxOf_append_of_mem (by simp),idx_map Sum.inl_injective,List.idxOf_finRange]
    rfl
  | inr i =>
    unfold line
    rw [List.idxOf_append_of_notMem (by simp),idx_map Sum.inr_injective,List.length_map,List.length_finRange]
    rfl

theorem previous (d : l.Nodup) {r' t' : List (Stop V n)}
    (j : line n l = r' ++ e::t')
    (v : rank l e' < rank l e) : e' ∈ r' :=
  idx_before (nodup_line d) j (by rwa [idx_line,idx_line])


end
end FastLDMI.Atoll
