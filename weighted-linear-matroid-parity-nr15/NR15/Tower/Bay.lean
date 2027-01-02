import NR15.Tower.Head

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tower

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR15.Ridge NR15.Crown
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x : Fin n} {a b : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {κ : Archive F (Fin n)} {f : ℕ → ℕ}



namespace Node
variable (v : Node a j d s h P)
include v

theorem bay_eq (e : a i = j) (y : l ≤ high (child d) i) :
    bay (⟨a,h⟩ : Deck F n) (l+1) i = bay (child d) l i := by
  ext x
  change (a x = a i ∧ l + 1 ≤ high (⟨a,h⟩ : Deck F n) x ∧
      Ridge.tip (⟨a,h⟩ : Deck F n) (l+1) x = Ridge.tip (⟨a,h⟩ : Deck F n) (l+1) i) ↔
    (d.pin x = d.pin i ∧ l ≤ high (child d) x ∧
      Ridge.tip (child d) l x = Ridge.tip (child d) l i)
  rw [e,v.tip_eq e y]
  constructor
  · rintro ⟨m,b,u⟩
    rw [v.height m] at b
    have g := Nat.le_of_succ_le_succ b
    rw [v.tip_eq m g] at u
    exact ⟨(v.old_tip m g).1.symm.trans (by rw [u];exact (v.old_tip e y).1),g,u⟩
  rintro ⟨m,b,u⟩
  have r : a x = j := v.inside.subset _ (v.inside.child i e) m
  rw [v.height r,v.tip_eq r b]
  exact ⟨r,Nat.succ_le_succ b,u⟩

theorem label (e : a i = j) (y : l < high (child d) i)
    (z₀ : Label κ (child d) π i l k) : Label κ ⟨a,h⟩ π i (l+1) k := by
  refine ⟨fun x => ?_,?_,?_⟩
  · rw [v.bay_eq e y.le,z₀.area]
  · rw [z₀.time,v.time_eq e y]
  rw [v.quote_eq e y,z₀.base]

end Node

theorem first (e : a i = j) :
    bay (⟨a,h⟩ : Deck F n) 0 i = part a j := by
  ext k
  simp only [bay,zone,part,Set.mem_ofPred,zero_tip,Nat.zero_le,true_and,and_self,e]


end NR15.Tower
