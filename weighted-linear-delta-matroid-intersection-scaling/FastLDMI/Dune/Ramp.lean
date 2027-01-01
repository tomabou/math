import FastLDMI.Dune.Draft

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dune
open Arms Polar Port Gale Coast Arms.TJ
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u d H δ : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {k₀ n n' n₁ n₂ : ℕ} {v : Axis V}
open Coordinates Dag Scalar

variable [DecidableEq K]

theorem ramp (v : Axis V) (k : ℕ)
    (w : Fielding h q B H p l r) (c : Calm h B A.zone)
    (a : Bright h B A) (m : p ∈ A.zone) (g : r.length ≤ 2^k) :
    ∃ P t n, Draft v k l r h q B A p H P t n ∧ Tinted B P ∧ Plan h q B A p H l r P t ∧
      n ≤ rate k*(v.len+1)*(r.length+1) := by
  obtain ⟨d,i⟩ := pivot_eq v p K
  obtain ⟨L,t,n,z⟩ := Gale.run v (p::l) r h B A.zone (Star.unitVec K p)
  obtain ⟨y,e⟩ := z.correct (w.setup c m)
  obtain ⟨R,X,rfl,u⟩ := choose y (w.paired _) m
  have hs : H ⊆ X.zone := fun j n => u.bright.whole _ u.mem _
    (((w.fiber _).mp n).trans w.fixed.symm)
  have b := w.mirror.sub (s := Hᶜ) (t := A.zone \ X.zone) fun _ l =>
    mem_compl.mpr (fun f => (mem_sdiff.mp l).2 (hs f))
  have q₀ := u.clean b
  obtain ⟨N,s,j,o⟩ := poured v (B p) q₀
  obtain ⟨q₁,j₀⟩ := o.correct q₀
  have down := q₁.flow.march.sub
  obtain ⟨_,r₁,v₁⟩ := Spoke.sizes w.row v
  have b₁ : t.card ≤ r.length := by
    rw [r₁];exact card_le_card fun _ l => mem_compl.mpr (fun f =>
      disjoint_left.mp u.cut.disjoint l (hs f))
  have b₂ := (card_le_card down).trans b₁
  have empty (s) : Sparse q B s ∅ id := by constructor <;> simp
  obtain ⟨Y,h₁,r₂,t₂,u₀,c₂⟩ := Seed.split v
    (q₀.restrict down (q₁.flow.march.whole q₀.whole)) (empty s) (b₂.trans g)
  have l₁ := u.sail a (w.paired _) b q₁ t₂
  have h₂ := u.tail w.fiber w.pivot w.sub
  have r₀ := (without_eq v X.zone H).1
  have z₀ := u.march
  obtain ⟨e₁,e₂⟩ := total z₀
  obtain ⟨e₃,e₄⟩ := total (visible q₁ (u.side b) w.fix).march
  have l₂ := card_le_univ A.zone
  rw [←v.length_eq] at l₂
  rw [←d] at z
  refine ⟨_,_,_,.run z o r₂,
    ((first u (w.paired _)).join (second u b q₁)).join (last u₀),⟨w,c,a,?_,?_⟩,?_⟩
  · rw [r₀,union_sdiff_of_subset hs];exact l₁
  · rw [r₀];exact h₂
  rw [TF.emitCost_eq,TF.emitCost_eq,TF.emitCost_eq,List.length_append,List.length_singleton]
  have j₁ := j₀.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ b₁) 2))
  exact sum_le (by omega) b₂ (by omega) (by omega) e j₁ c₂ i (without_eq _ _ _).2.2



end
end FastLDMI.Dune
