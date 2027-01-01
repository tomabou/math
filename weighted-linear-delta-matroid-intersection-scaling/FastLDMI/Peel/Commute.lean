import FastLDMI.Peel.Chunk

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Peel
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing Scant
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}

theorem bumps {δ δ' : V → K} (x : δ j = 0) (i : V) :
    bump i δ * bump j δ' = 0 := by
  ext a b
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply sum_eq_zero
  intro t _
  by_cases d : t = j
  · subst t; simp [bump,x]
  simp [bump,d]

theorem fans {o' : Event V K} (e : Legal C o) (h : Legal U o')
    (d : Disjoint o.scope o'.scope) : Commute (Veil.act o) (Veil.act o') := by
  have l : dir false o o'.hub = 0 := by
    have r : Legal o.scope o := {e with scope := Subset.rfl}
    exact r.zero _ (disjoint_left.mp d · h.hub)
  have m : dir false o' o.hub = 0 := by
    have r : Legal o'.scope o' := {h with scope := Subset.rfl}
    exact r.zero _ (disjoint_left.mp d e.hub)
  rw [← map_false e.on,← map_false h.on,Commute,SemiconjBy]
  simp only [Shear.map,Shear.add,Matrix.mul_add,Matrix.add_mul,bumps l,bumps m,
    Matrix.mul_one,Matrix.one_mul,add_zero,add_assoc]
  rw [add_comm (bump o.hub (dir false o))]

theorem acts (L : Unroll.Path P U s) (d : Disjoint (s α).scope (s γ).scope) :
    Commute (Veil.act (s α)) (Veil.act (s γ)) := by
  have g (a) : Legal (s a).scope (s a) :=
    ⟨Subset.rfl,(L.step a).hub,Veil.pivot (L.step a),fun _ t => (L.step a).mask t⟩
  exact fans (g α) (g γ) d

def prod (s : Fin k → Event V K) (J : Finset (Fin k)) := ((tape s J).map Veil.act).prod

@[simp] theorem prod_empty : prod s ∅ = 1 := by simp [prod,tape]

theorem prod_cons (d : ∀ a ∈ J, a < u) :
    prod s (insert u J) = Veil.act (s u) * prod s J := by
  rw [prod,tape_cons d,List.map_cons,List.prod_cons]; rfl

theorem blocks (L : Unroll.Path P U s) (d : ∀ a ∈ J, Disjoint (s u).scope (s a).scope) :
    Commute (Veil.act (s u)) (prod s J) := by
  apply Commute.list_prod_right
  intro b e
  obtain ⟨o,i,rfl⟩ := List.mem_map.mp e
  obtain ⟨a,n,rfl⟩ := List.mem_map.mp i
  exact acts L (d _ ((mem_sort (· ≥ ·)).mp n))

end
end FastLDMI.Peel
