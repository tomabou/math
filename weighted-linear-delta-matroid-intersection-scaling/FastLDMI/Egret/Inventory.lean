import FastLDMI.Ibis.Core
import FastLDMI.Heron.Extract

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Egret
open Global.Finder Arms Polar Reef Crag Ibis
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}
    {ρ : U → ℤ} {m : Heavy.Machine U K} {γ n c N : ℕ} {w₀ : Axis U}
    {T : Folio U V K} {Y : List (Stub U V)}


def names (Z : List (Ink U V K)) := Z.filterMap Ink.name

@[simp] theorem names_mem : i ∈ names Z ↔ occurs Z i := List.mem_filterMap

theorem partition (Z : List (Ink U V K)) :
    (names Z).length + (special Z).length = Z.length := by
  induction Z with
  | nil => rfl
  | cons e Z ih =>
    unfold names Crag.special at *
    cases v : e.name <;>
      simp only [List.filterMap_cons,List.filter_cons,List.length_cons,v,
        Option.isNone_none,Option.isNone_some,if_true,Bool.false_eq_true,if_false] <;>omega

theorem no_dup (h : A.toFinset.card = A.length) : A.Nodup := by
  induction A with
  | nil => simp
  | cons i A ih =>
    rw [List.toFinset_cons,List.length_cons] at h
    by_cases n : i ∈ A
    · rw [insert_eq_of_mem (List.mem_toFinset.mpr n)] at h
      have := List.toFinset_card_le A
      omega
    rw [card_insert_of_notMem (mt List.mem_toFinset.mp n),Nat.add_right_cancel_iff] at h
    exact .cons n (ih h)

structure Pool (k : U) (Z : List (Ink U V K)) (A : List U) : Prop where
  nd : A.Nodup
  mem : ∀ i, i ∈ A ↔ i ≠ k ∧ ¬occurs Z i

include g₀

theorem names_nodup (p₀ : L.entries = P ++ Z) : (names Z).Nodup := by
  induction Z generalizing P with
  | nil => simp [names]
  | cons e Z ih =>
    have u := ih (P:=P++[e]) (by rw [p₀];simp)
    rw [names,List.filterMap_cons]
    cases z : e.name with
    | none => exact u
    | some i =>
      exact .cons (fun m => (lt_irrefl _ (g₀.order _ _ _ p₀ _ z _
        (names_mem.mp m)))) u

theorem live_name (h : i ∈ names L.entries) : i ≠ k :=
  (g₀.named _ (names_mem.mp h)).2.2.1

theorem pool_union (v : Pool k L.entries A) (i : U) :
    i ∈ A ++ names L.entries ↔ i ≠ k := by
  rw [List.mem_append,v.mem]
  constructor
  · rintro (z|z)
    · exact z.1
    exact live_name (g₀:=g₀) z
  intro n
  by_cases e : occurs L.entries i
  · exact .inr (names_mem.mpr e)
  exact .inl ⟨n,e⟩

include w
theorem pool_length (v : Pool k L.entries A) : A.length = (special L.entries).length := by
  have n : (A ++ names L.entries).Nodup := by
    refine List.nodup_append.mpr ⟨v.nd,names_nodup (g₀:=g₀) (P:=[]) rfl,?_⟩
    rintro i m j t rfl
    exact ((v.mem _).mp m).2 (names_mem.mp t)
  have u : (A ++ names L.entries).toFinset = univ.erase k := by
    ext i;rw [List.mem_toFinset,pool_union (g₀:=g₀) v];simp
  have c := List.toFinset_card_of_nodup n
  rw [u,card_erase_of_mem (mem_univ k),card_univ,List.length_append] at c
  have := Rules.length (w:=w) (g₀:=g₀)
  have := partition L.entries
  omega

end
end FastLDMI.Egret
