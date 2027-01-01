import FastLDMI.Stability.Split

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {R N : Change V K} {h : V} {u v : H V → K}
  [Fintype I] [DecidableEq I] {g : V → I} {a : Heads g} {i j : I}

def paint (g : V → I) (c : I → Bool) : Changes g K :=
  fun k => if c k then 1 else 0

theorem painted (g : V → I) (c : I → Bool) (x : H V → K) (k : I) :
    atH g k (weave g (paint g c) *ᵥ x) = if c k then atH g k x else 0 := by
  rw [weave_mv,paint]; split <;> simp

theorem Flat.sub (d : Flat R h u) (b : Flat R h v) : Flat R h (u-v) := by
  unfold Flat
  rw [mulVec_sub]
  exact show Y h (R *ᵥ u) - Y h (R *ᵥ v) = 0 from sub_eq_zero.mpr (d.trans b.symm)

theorem Witness.painted_split (w : Witness R h a) (r : Iso R)
    (e : ∀ S : Rep V K, Plane S → Polar.Even S → Polar.Even (R * S))
    {c : I → Bool} (x : c i = true) (y : c j = false) :
    ¬ Stays R h (weave g (paint g c)) := by
  intro s
  obtain ⟨v,nv⟩ := probe r h a i
  obtain ⟨b,nb⟩ := probe r h a j
  obtain ⟨P,p,t⟩ := w _ nv
  obtain ⟨Q,q,z⟩ := w _ nb
  let M : Family g K := fun k => if c k then Q k else P k
  have ok : Valid a M := by
    intro k; unfold M; split
    · exact q k
    · exact p k
  obtain ⟨u,d,f,n⟩ := meet r h ok e
  have du := (on_iff ..).mp d
  let N := (weave g (paint g c) : Change V K)
  have z₀ : N *ᵥ u = 0 := by
    apply z _ _ (s u f)
    · rw [lone_test,painted,y,if_neg Bool.false_ne_true]; simp [polar,energy]
    apply (on_iff ..).mpr
    intro k
    rw [painted]
    split
    · rename_i ck; simpa only [M,if_pos ck] using du k
    · exact On.zero _
  have z₁ : u - N *ᵥ u = 0 := by
    apply t _ _ (f.sub (s u f))
    · rw [lone_test]
      change polar (atH g i u - atH g i (N *ᵥ u)) v = 0
      rw [painted,if_pos x,sub_self]; simp [polar,energy]
    apply (on_iff ..).mpr
    intro k
    change On (P k) (atH g k u - atH g k (N *ᵥ u))
    rw [painted]; split
    · rw [sub_self]; exact On.zero _
    · rename_i ck; rw [sub_zero]; simpa only [M,if_neg ck] using du k
  exact n ((sub_eq_zero.mp z₁).trans z₀)

end
end FastLDMI.Stability
