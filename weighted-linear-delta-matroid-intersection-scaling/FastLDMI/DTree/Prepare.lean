import FastLDMI.DTree.Wire

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

open MM Arms.Dag

/-! # Two metered trial rows and the node input -/

namespace Wire
variable {r : W → K}

def two (v : Index W) (s : Traverse.Entry V K) (ρ : W → V) (o : W) (r : W → K) :
    Result (Matrix Bool W K) :=
  let a := v.fill 0 (fun i => ⟨if s.item.low.q (ρ o) = s.item.low.q (ρ i) then
      s.item.row (ρ i) else 0,steps [.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.write]⟩)
  let b := v.fill 0 (fun i => ⟨if i = o then 0 else r i,
    steps [.read,.read,.jump,.read,.read,.write]⟩)
  ⟨Matrix.of (Star.target a.value b.value),a.cost+b.cost+
    steps [.read,.read,.read,.jump,.read,.read,.read,.jump,.write,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem two_ok (v : Index W) (s : Traverse.Entry V K) (ρ : W → V) (o : W) (r : W → K) :
    (two v s ρ o r).value = look o (pulledRow s ρ o) r ∧
      (two v s ρ o r).cost ≤ 26+39*Fintype.card W := by
  obtain ⟨a,p⟩ := v.fill_spec (n:=19) 0 (fun i => ⟨pulledRow s ρ o i,19⟩)
    (pulledRow s ρ o) (fun _ => rfl) (fun _ => le_rfl)
  obtain ⟨b,q⟩ := v.fill_spec (n:=6) 0 (fun i => ⟨away o r i,6⟩)
    (away o r) (fun _ => rfl) (fun _ => le_rfl)
  refine ⟨congrArg₂ (fun a b => Matrix.of (Star.target a b)) a b,?_⟩
  change (v.fill 0 (fun i => ⟨pulledRow s ρ o i,19⟩)).cost+
    (v.fill 0 (fun i => ⟨away o r i,6⟩)).cost+10 ≤ _
  rw [v.length] at p q
  omega

def prepare (v : Index W) (s : Traverse.Entry V K) (ρ : W → V) (o : W) (r : W → K) :
    Result (Matrix Bool Bool K × Matrix Bool W K) :=
  let a := applyTo v s ρ o r true
  let q := two v s ρ o a.value
  ⟨(bar (a.value o),q.value),a.cost+q.cost+steps
    [.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.jump,
      .read,.read,.read,.write,.write,.write,.add,.write,.write]⟩

theorem prepare_ok (v : Index W) (s : Traverse.Entry V K) (ρ : W → V) (o h : W)
    (r : W → K) (w : Warp s ρ o h) (g : Good s) :
    let f := r ᵥ* wire s ρ o h
    (prepare v s ρ o r).value = (bar (f o),look o (pulledRow s ρ o) f) ∧
      (prepare v s ρ o r).cost ≤ 78+39*Fintype.card W+80*area s := by
  obtain ⟨a,b⟩ := apply_ok v s ρ o h r true
  obtain ⟨p,q⟩ := two_ok v s ρ o (applyTo v s ρ o r true).value
  change _ = r ᵥ* wire s ρ o h at a
  simp only [prepare,p,steps,List.length_cons,List.length_nil,Prod.mk.injEq]
  rw [area_eq w g]
  exact ⟨by rw [a]; simp,by omega⟩

def respond (v : Index W) (s : Traverse.Entry V K) (ρ : W → V) (o : W)
    (b : Answer W K) : Result (Answer W K) :=
  let z := applyTo v s ρ o b.ray false
  ⟨⟨b.chosen,z.value⟩,z.cost+steps [.read,.read,.read,.read,.read,.read,.read,.jump,
    .read,.write,.write]⟩

theorem respond_ok (v : Index W) (s : Traverse.Entry V K) (ρ : W → V) (o h : W)
    (b : Answer W K) (w : Warp s ρ o h) (g : Good s) :
    (respond v s ρ o b).value = react s ρ o h b ∧
      (respond v s ρ o b).cost ≤ 41+80*area s := by
  obtain ⟨a,q⟩ := apply_ok v s ρ o h b.ray false
  simp only [respond,a,steps,List.length_cons,List.length_nil]
  rw [area_eq w g]
  exact ⟨rfl,by omega⟩

end Wire

end
end FastLDMI.DTree
