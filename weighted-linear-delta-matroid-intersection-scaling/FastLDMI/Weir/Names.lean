import FastLDMI.Weir.Pass

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Weir
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j : U} {x y : U → K} {g f : V → K} {v : V} {s t d a : Finset V}
    {A X Y : Site V K} {c N b n b' n' : ℕ} {z : Bool} {p : V}
    {C : Context U V K} {L M : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K} {T W : Folio U V K}
    {J : List U} {r : Record U K}

variable {w : Bridge C s f A t z} {j₀ : Tail C f A t a}
    {h : Correct C A L} {k : Correct C (full t f p) M}


namespace Bridge
include w h k

theorem names (j : occurs (weave z a L M).entries i) :
    C.embed i ∈ C.arms ∧ i ≠ C.blank ∧ i ≠ C.pivot ∧ C.embed i ∈ s := by
  rcases Weir.any.mp j with j|j
  · obtain ⟨b,d,e,y⟩ := h.named _ j
    exact ⟨b,d,e,w.head y⟩
  obtain ⟨b,d,e,y⟩ := k.named _ j
  exact ⟨b,d,e,w.tail y⟩

theorem hides (j : occurs (weave z a L M).entries i) (d : e ∈ special (weave z a L M).entries) :
    e.vec i = 0 := by
  rw [whole] at d
  rcases Weir.any.mp j with j|j <;> rcases List.mem_append.mp d with d|d
  · obtain ⟨v,y,rfl⟩ := List.mem_map.mp d
    exact h.hides _ j v y
  · exact by_contra fun z => disjoint_left.mp w.split.disjoint
      (h.named _ j).2.2.2 (k.within _ (List.mem_filter.mp d).1 _ z)
  · obtain ⟨v,y,rfl⟩ := List.mem_map.mp d
    exact by_contra fun z => disjoint_left.mp w.split.disjoint
      (h.within v (List.mem_filter.mp y).1 _ z) (k.named _ j).2.2.2
  exact k.hides _ j _ d

theorem free (v : occurs (weave z a L M).entries i) (j : ℕ) :
    (weave z a L M).roots j i = 0 := by
  rcases Weir.any.mp v with v|v
  · rw [w.present (h:=h) v];exact h.free _ v j
  rw [w.later (k:=k) v];exact k.free _ v j

theorem ordinary (t : e ∈ (weave z a L M).entries) (y : e.name = some i) (x : U → K) :
    act x e = x i + Jet.value (weave z a L M).rods ((weave z a L M).cash x) i := by
  rcases List.mem_append.mp t with t|t
  · obtain ⟨u,d,rfl⟩ := List.mem_map.mp t
    rw [w.present (h:=h) (i:=i) ⟨u,d,y⟩]
    exact h.ordinary _ d _ y x
  rw [w.later (k:=k) (i:=i) ⟨e,t,y⟩]
  exact k.ordinary _ t _ y x

theorem length : (weave z a L M).rods.length = L.rods.length + M.rods.length := by
  cases z with
  | true => simp [weave,(k.idle (w.outside rfl)).1]
  | false => simp [weave,(h.idle (w.no rfl)).1]

end Bridge


end
end FastLDMI.Weir
