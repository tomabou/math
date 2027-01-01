import FastLDMI.Crag.Folio

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Crag
open Global.Finder Arms Polar Gale Shoal Reef
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j k p : U} {x y : U → K} {z : V} {g : V → K} {q : U → ℤ} {S : Slots U}
    {s t d : Finset V} {A X Y : Site V K} {N β b n : ℕ}

variable {C : Context U V K} {L : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K}


variable {D E : Type} {a : D → E} {l : List D} {r t : List E} {v : E} {f : E → K}

theorem mapped (h : l.map a = r ++ v :: t) :
    ∃ L u R, l = L ++ u :: R ∧ r = L.map a ∧ v = a u ∧ t = R.map a := by
  obtain ⟨P,S,e,h,y⟩ := List.map_eq_append_iff.mp h
  obtain ⟨m,Q,rfl,z,j⟩ := List.map_eq_cons_iff.mp y
  exact ⟨_,_,_,e,h.symm,z.symm,j.symm⟩

theorem hush_map : Hush f (l.map a) ↔ Hush (f ∘ a) l := by simp [Hush]

theorem first_map : First f v (l.map a) ↔ ∃ u, First (f ∘ a) u l ∧ v = a u := by
  constructor
  · rintro ⟨P,R,h,m,b⟩
    obtain ⟨Q,u,S,o,rfl,rfl,rfl⟩ := mapped h
    exact ⟨_,⟨_,_,o,hush_map.mp m,b⟩,rfl⟩
  rintro ⟨u,⟨Q,S,rfl,m,b⟩,rfl⟩
  exact ⟨_,_,by rw [List.map_append,List.map_cons],hush_map.mpr m,b⟩

theorem special_map {a : D → Ink U V K} :
    special (l.map a) = (l.filter fun x => (a x).name.isNone).map a := by
  simp [special,List.filter_map,Function.comp_def]

theorem first_or (f : D → K) (l : List D) : Hush f l ∨ ∃ u, First f u l := by
  induction l with
  | nil => exact Or.inl hush_nil
  | cons a l i =>
    by_cases h : f a = 0
    · rcases i with m|⟨u,P,R,j,b,x⟩
      · exact Or.inl (hush_cons.mpr ⟨h,m⟩)
      exact .inr ⟨_,a::P,R,by rw [j];rfl,hush_cons.mpr ⟨h,b⟩,x⟩
    exact .inr ⟨_,[],l,rfl,hush_nil,h⟩


end
end FastLDMI.Crag
