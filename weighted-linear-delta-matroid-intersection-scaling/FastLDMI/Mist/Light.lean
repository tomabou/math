import FastLDMI.Atoll.Reach

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Mist
open Arms Polar Port Gale Coast Star
open Arms.Portal Shoal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}

open Dag Stop
variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K} {d₀ : I → Finset V}
    {M L₀ N₀ : List (Band I V K)} {e e' : Stop V n} {a a' w : Finset I}
    {C : Board I K} {X₀ : Band I V K} {i₀ j₁ : I}

open Wave Reef Atoll
variable {p₀ k₀ : I} {U J : Finset I} {T : List (I × I)}
    {z : Stop V n → Column I K} {b : Stop V n → Bool}
    {W : List (Stop V n × Note I K)} {Z : Footer I K}
    {c : Cell (Stop V n) I K} {o : Order I}
    {u₀ : I → V → K} {x₀ : Column I K}

variable [DecidableEq K]


variable {δ : Finset V} {ρ : I → K} {ξ : Stop V n → K}

variable {r₀ : Panel h q B A p H l r M t m F j₀ v d₀}


omit [DecidableEq K] in
theorem silent (h : V → V) (t : Portal V K)
    (a : t.F x = 0) (w : ∀ X ∈ P, B X.pivot ⬝ᵥ x = 0) :
    (t.process h B P).F x = 0 := by
  induction P generalizing t with
  | nil => exact a
  | cons X P ih =>
    exact ih (t:=t.advance h B X)
      (advance_F_zero.mpr ⟨a,fun _ _ => .inr (w X (.head _))⟩)
      (fun Y m => w Y (.tail _ m))

include r₀

omit [DecidableEq K] in
theorem site (y : X₀ ∈ M) :
    Clean q B X₀.site.zone ∧ X₀.site.Active q B ∧ X₀.via.Nonempty := by
  have u := r₀.plan.route.lane
  have m : X₀.site ∈ sites M := List.mem_map_of_mem y
  have c := u.clean_site r₀.plan.calm m
  have a := (u.march.member m).1
  exact ⟨c,a,(r₀.ready _ y).has a c⟩

theorem light (b : Screen B A.normal v M C) (y : X₀ ∈ M) :
    ∃ i ∈ X₀.via, i ∈ lights C := by
  obtain ⟨c,a,_⟩ := site (r₀:=r₀) y
  have m := r₀.plan
  have k := m.route.lane.journey
  obtain ⟨P,R,e⟩ := List.append_of_mem y
  rw [e,sites,List.map_append,List.map_cons] at k
  obtain ⟨_,o,j⟩ := k.split
  obtain ⟨s',a',rfl,d,k'⟩ := j.step
  rcases o.light m.calm m.active a' d
    ⟨p,k'.sub (mem_union_left _ m.fielding.pivot)⟩ with u|⟨Y,f,u⟩
  · obtain ⟨i,x,w⟩ := (r₀.ready _ y).reached c a u
    refine ⟨i,x,mem_filter.mpr ⟨mem_univ _,Or.inl ?_⟩⟩
    rwa [b.line _ _ _ e _ (Band.mem x)]
  obtain ⟨Y,z,rfl⟩ := List.mem_map.mp f
  have j := List.mem_append_left (X₀ :: R) z
  rw [←e] at j
  obtain ⟨l,r⟩ := (site (r₀:=r₀) j).2.2
  obtain ⟨i,x,w⟩ := (r₀.ready _ y).reached c a u
  refine ⟨i,x,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨l,?_⟩⟩⟩
  rwa [b.prior _ _ _ e _ (Band.mem x) _ z _ r]


end
end FastLDMI.Mist
