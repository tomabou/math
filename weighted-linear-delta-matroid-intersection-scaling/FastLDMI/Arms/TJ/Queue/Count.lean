import FastLDMI.Arms.TJ.Queue.Ready

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable [DecidableEq K]

theorem card (A I : Type) [Fintype A] [Fintype I] :
    Fintype.card (Idx A I) = Fintype.card A + Fintype.card I := by
  rw [← Fintype.card_congr toLex,Fintype.card_sum]

theorem card_push (A : Type) [LinearOrder A] [Fintype A] (t : Finset I) :
    (push A t).card = t.card :=
  card_image_of_injective _ (fun _ _ e => pos_eq.mp e)

theorem card_bundle (a : A) (t : Finset I) : (bundle a t).card = t.card+1 := by
  rw [bundle,card_insert_of_notMem src_push,card_push]

theorem budget (a : A) :
    potential (lights (feed π J H)) univ (unify a) + Fintype.card A ≤
      (lights (feed π J H)).card + Fintype.card (Idx A I) + 1 := by
  let M := lights (feed π J H)
  let S := (univ.erase a).image (src (I:=I))
  have k : S.card+1 = Fintype.card A := by
    unfold S
    rw [card_image_of_injective _ (fun _ _ e => src_eq.mp e),
        card_erase_add_one (mem_univ _),card_univ]
  have y : S ⊆ M := by
    intro i m
    obtain ⟨b,_,rfl⟩ := mem_image.mp m
    exact light_src
  have e : Disjoint S (roots M (unify a)) := by
    apply disjoint_left.mpr
    intro i m n
    obtain ⟨b,u,rfl⟩ := mem_image.mp m
    exact (mem_erase.mp u).1 (src_eq.mp (mem_roots.mp n).2.symm)
  have t := card_le_card (union_subset y
    (show roots M (unify a) ⊆ M from filter_subset ..))
  rw [card_union_of_disjoint e] at t
  rw [potential,card_univ]
  unfold M at t
  omega

theorem Program.count {U : Finset (Idx A I)} {φ : Idx A I → Idx A I}
    {S : List (Script (Idx A I) K)}
    (p : Program h B s l C v z L J T π H)
    (e : ∀ b, a₀ ≤ b)
    (m : Series (symbols (feed π J H)) (lights (feed π J H)) univ
      (unify a₀) (Lane.tags A T) U φ S) :
    entries S ≤ Fintype.card I ∧ nodes S ≤ 28*Fintype.card I := by
  have a := p.paint e 0
  rw [wide_zero] at a
  obtain ⟨u,-,y,x⟩ := m.count a (.refl _ _) (fun _ => rfl)
  have b := potential_pos u ⟨src a₀,light_src⟩
  have c := budget (π:=π) (J:=J) (H:=H) a₀
  have t := p.scheme.order.small
  rw [Lane.tags,List.length_map] at x
  rw [card] at c
  omega

end Queue

end
end FastLDMI.Arms.TJ
