import NR53.SignedStart

/-! Connect the planned width to the post-tie array. The dictionary
can have been computed after arbitrary plane-preserving operations. -/
set_option autoImplicit false
namespace NR53.Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
  {H : Type} [Fintype H] {D₀ : Skew.Family F (Fin n) (Ordinary.Name p S)}
  {R : Skew.Hubs D₀ H} {e : LocalAxes J S ≃ Fin m}
  {place : Ordinary.End p S → Fin n} {g : Fin n → Prop}
  {x : Front.PricedData F} {d : Mem ℕ}
variable {key : Ordinary.Key F}

namespace ForSet
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "Y" => plan X
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)

theorem using_key (u : Ordinary.Presents A J S W D key)
    (h : Feasible A W D J S) (endpoints : ∃ f, G.Maxima A W D J S f)
    (full : Completed A K ∅) :
    Instruction G A W D J S (readTree m (sendTrials X key.1 key.2)) := by
  obtain ⟨B,n,N,R,e,l,j,s,q,z⟩ := u
  have y := q.adjust v z (fun i => b.adjust_price (p := p) (a := a) v i.val)
  have m := Ordinary.trial_gaps y z ((s _ _).mpr h.basis) ((s _ _).mpr full)
  apply b.instruction v h endpoints
  simp only [Gaps,Augment,s] at m ⊢
  exact m

end ForSet
end NR53.Forest
