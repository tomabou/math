import FastLDMI.Ibis.Ordinary

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Ibis
open Global.Finder Arms Polar Reef Crag
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}


namespace Rules
include τ g₀

theorem adjust (m : i ∉ J) (u : ¬(record k L.entries tag pick).higher i x) :
    ∃ c, Jet.through (record k L.entries tag pick) i (Function.update x i c) := by
  obtain ⟨e,v,y,h₁⟩ := Labels.ordinary (b:=τ) m
  obtain ⟨P,R,w⟩ := List.mem_iff_append.mp v
  have z : Hush (act x) P := (Labels.hush (pick:=pick) (b:=τ) w).mp (by rwa [h₁])
  let c := -Jet.value L.rods (L.cash x) i
  have eq : ∀ j ∈ J, Function.update x i c j = x j :=
    fun j n => Function.update_of_ne (fun b : j = i => m (b ▸ n)) _ _
  have q' := cash (g₀:=g₀) (τ:=τ) eq
  refine ⟨c,(Labels.zero (b:=τ) w y).mpr ⟨fun b t => ?_,?_⟩⟩
  · have m' := earlier w t
    rw [← z b t]
    cases j : b.name with
    | none => exact same (g₀:=g₀) (τ:=τ) (by simp [special,j,m']) eq
    | some a =>
      have n : a ≠ i := by
        rw [← τ.preserve _ m' _ j,← h₁]
        exact Labels.prev_ne (b:=τ) w t
      rw [g₀.ordinary _ m' _ j,g₀.ordinary _ m' _ j,q',Function.update_of_ne n]
  rw [g₀.ordinary _ v _ y,q',Function.update_self]
  exact neg_add_cancel _

theorem pivot : p ∈ J := by
  by_contra m
  exact (g₀.named p ((τ.outside _).mp m)).2.2.2 rfl

theorem hub : h ∈ J := by
  by_contra m
  exact (g₀.named h ((τ.outside _).mp m)).2.1 rfl

theorem guide (t : f p ≠ 0) :
    Jet.Guide S B f h (record k L.entries tag pick) J := by
  refine ⟨⟨p,pivot (g₀:=g₀) (τ:=τ),t⟩,hub (g₀:=g₀) (τ:=τ),
    fun _ m => (g₀.named _ ((τ.outside _).mp m)).1,
    fun _ m _ j => stable (τ:=τ) (g₀:=g₀) m j,?_,?_,
    fun _ m _ n => adjust (τ:=τ) (g₀:=g₀) m n⟩
  · intro i m x a j b l
    obtain ⟨e,v,y,g⟩ := Labels.ordinary (b:=τ) m
    obtain ⟨P,R,w⟩ := List.mem_iff_append.mp v
    exact g₀.pass _ _ _ w _ y x ((Labels.hush (b:=τ) (pick:=pick) w).mp (by rwa [g]))
      j b (.inl l)
  intro i m x a
  obtain ⟨e,v,y,g⟩ := Labels.ordinary (b:=τ) m
  obtain ⟨P,R,w⟩ := List.mem_iff_append.mp v
  obtain ⟨u,g'⟩ := (Labels.zero (b:=τ) w y).mp a
  exact g₀.pass _ _ _ w _ y x u i (g₀.named _ ((τ.outside _).mp m)).1 (.inr ⟨rfl,g'⟩)

theorem rods : Jet.Line S q (record k L.entries tag pick) J L.rods :=
  g₀.line _ _ (Labels.barrier (b:=τ))
end Rules

end
end FastLDMI.Ibis
