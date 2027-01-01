import FastLDMI.Coast.Prepare

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {k₀ n n' n₁ n₂ : ℕ} {v : Axis V}
open Coordinates Dag Scalar


variable [DecidableEq K]

def rate (k : ℕ) := 110000 + DNS.budget k

theorem sum_le {a b c i j x y z e l u : ℕ}
    (s : b ≤ a) (n : c ≤ b) (d : l ≤ a) (f : u ≤ b)
    (t : i ≤ 55000*(a+1)*(b+1)) (o : j ≤ 44000*(b+1)^2)
    (p : x ≤ 7*e*c^2+10) (m : y ≤ 4+a*11) (w : z ≤ 60*(a+1)) :
    y+i+j+x+z+(2+5*(l+1))+(2+5*l)+(2+5*l)+(2+5*u)+31 ≤
      (110000+(7*e+10))*(a+1)*(b+1) := by
  have q : (b+1)^2 ≤ (a+1)*(b+1) := by rw [sq];gcongr
  have r : c^2 ≤ (a+1)*(b+1) := le_trans (by gcongr;omega) q
  nlinarith [Nat.mul_le_mul_left (7*e) r]

theorem ramp (v : Axis V) (k : ℕ)
    (w : Fielding h q B H p l r) (c : Calm h B A.zone)
    (a : Bright h B A) (m : p ∈ A.zone) (g : r.length ≤ 2^k) :
    ∃ P t n, Prepare v k l r h q B A p H P t n ∧ Plan h q B A p H l r P t ∧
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
  obtain ⟨Y,h₁,r₂,t₂,c₂⟩ := DNS.fresh v
    (q₀.restrict down (q₁.flow.march.whole q₀.whole)) (b₂.trans g)
  have l₁ := u.sail a (w.paired _) b q₁ t₂
  have h₂ := u.tail w.fiber w.pivot w.sub
  have r₀ := (without_eq v X.zone H).1
  have z₀ := u.march
  obtain ⟨e₁,e₂⟩ := total z₀
  obtain ⟨e₃,e₄⟩ := total (visible q₁ (u.side b) w.fix).march
  have l₂ := card_le_univ A.zone
  rw [←v.length_eq] at l₂
  rw [←d] at z
  refine ⟨_,_,_,.run z o r₂,⟨w,c,a,?_,?_⟩,?_⟩
  · rw [r₀,union_sdiff_of_subset hs];exact l₁
  · rw [r₀];exact h₂
  rw [TF.emitCost_eq,TF.emitCost_eq,TF.emitCost_eq,List.length_append,List.length_singleton]
  have j₁ := j₀.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ b₁) 2))
  exact sum_le (by omega) b₂ (by omega) (by omega) e j₁ c₂ i (without_eq _ _ _).2.2

theorem Prepare.correct (z : Prepare v k₀ l r h q B A p H P t n)
    (w : Fielding h q B H p l r) (c : Calm h B A.zone)
    (a : Bright h B A) (m : p ∈ A.zone) (g : r.length ≤ 2^k₀) :
    Plan h q B A p H l r P t ∧ n ≤ rate k₀*(v.len+1)*(r.length+1) := by
  obtain ⟨_,_,_,e,u⟩ := ramp v k₀ w c a m g
  obtain ⟨rfl,rfl,rfl⟩ := z.same e
  exact u


end
end FastLDMI.Coast
