import Rank2.Forest.UpperPatch

/-! One height polynomial works for all instances of the same
algorithm, including all dimensions, control labels and paths. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Upper
open Internal Space Meso Meso.Delay Code Run Circuit Loop Polynomial
variable {α : Type} {L m n p c h u w d b t : α → ℕ}
    {j : ∀ i, Design (m i) (n i) (p i)}


structure Case (k : ℕ) where
  m : ℕ
  n : ℕ
  p : ℕ
  d : ℕ
  c : ℕ
  h : ℕ
  design : Design m n p
  bound : design.H ≤ k*width m

theorem phase (f : Rates) (k : ℕ) :
    ∃ Q : ℕ[X], ∀ {m n p : ℕ} (j : Design m n p), j.H ≤ k*width m →
      ∀ c d h, Numerical.phaseH f j c d h ≤ Q.eval (c+d+m+h) := by
  let L := fun i : Case k => i.c + i.d + i.m + i.h
  have hm : Poly L Case.m := Poly.basic fun _ => by unfold L;omega
  have hc : Poly L Case.c := Poly.basic fun _ => by unfold L;omega
  have hd : Poly L Case.d := Poly.basic fun _ => by unfold L;omega
  have hh : Poly L Case.h := Poly.basic fun _ => by unfold L;omega
  have hr := Room.ready Case.design hm k Case.bound
  have h₂ := Poly.const L 2
  have ht := dense ((Poly.const L 4).mul (Room.widthP hm)) ((hh.add hc).add h₂)
  obtain ⟨Q,hQ⟩ := more h₂ (hr.complete f hd hc (hh.add hc) ht)
  exact ⟨Q,fun j hj c d h => hQ ⟨_,_,_,d,c,h,j,hj⟩⟩

theorem still (f : Rates) (k : ℕ) :
    ∃ Q : ℕ[X], ∀ {m p : ℕ} (j : Design m 0 p), j.H ≤ k*width m →
      ∀ c h d, Still.peakBound f j d c h ≤ Q.eval (c+h+m+d) := by
  let L := fun i : Case k => i.c + i.h + i.m + i.d
  have hm : Poly L Case.m := Poly.basic fun _ => by unfold L;omega
  have hc : Poly L Case.c := Poly.basic fun _ => by unfold L;omega
  have hd : Poly L Case.d := Poly.basic fun _ => by unfold L;omega
  have hh : Poly L Case.h := Poly.basic fun _ => by unfold L;omega
  have hr := Room.ready Case.design hm k Case.bound
  obtain ⟨Q,hQ⟩ := hr.complete f hd hc (more hh hc) (more hh hc)
  exact ⟨Q,fun j hj c h d => hQ ⟨_,0,_,d,c,h,j,hj⟩⟩

end Rank2.Forest.Epoch.Upper

