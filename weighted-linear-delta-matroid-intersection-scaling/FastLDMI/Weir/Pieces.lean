import FastLDMI.Weir.Bridge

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


@[simp] theorem extended : act x (extend a e) = act x e := rfl

@[simp] theorem named : (extend a e).name = e.name := rfl

theorem quiet : Hush (act x) (Z.map (extend a)) ↔ Hush (act x) Z :=
  Reef.hush_map (fun _ => rfl)

theorem first : First (act x) e (Z.map (extend a)) ↔
    ∃ u, e = extend a u ∧ First (act x) u Z :=
  Reef.first_map (fun _ => rfl)

theorem side : special (Z.map (extend a)) = (special Z).map (extend a) := by
  rw [Crag.special_map];rfl

theorem whole : special (weave z a L M).entries =
    (special L.entries).map (extend a) ++ special M.entries := by
  unfold weave special;rw [List.filter_append]
  exact congrArg (· ++ special M.entries) side

theorem cash : (special (weave z a L M).entries).map (act x) =
    (special L.entries).map (act x) ++ (special M.entries).map (act x) := by
  rw [whole,List.map_append,List.map_map];rfl

theorem found : occurs (Z.map (extend a)) i ↔ occurs Z i := by
  constructor
  · rintro ⟨u,v,t⟩
    obtain ⟨j,n,rfl⟩ := List.mem_map.mp v
    exact ⟨_,n,t⟩
  rintro ⟨u,v,t⟩
  exact ⟨_,List.mem_map_of_mem v,t⟩

theorem occurs_append : occurs (P ++ R) i ↔ occurs P i ∨ occurs R i := by
  constructor
  · rintro ⟨e,v,d⟩
    exact (List.mem_append.mp v).imp (fun j => ⟨_,j,d⟩) (fun j => ⟨_,j,d⟩)
  rintro (⟨e,u,v⟩|⟨e,u,v⟩)
  · exact ⟨_,List.mem_append_left _ u,v⟩
  exact ⟨_,List.mem_append_right _ u,v⟩

theorem any : occurs (weave z a L M).entries i ↔ occurs L.entries i ∨ occurs M.entries i :=
  occurs_append.trans (or_congr found Iff.rfl)

theorem split (b : (weave z a L M).entries = P ++ e :: R) :
    (∃ Q v T, L.entries = Q ++ v :: T ∧ P = Q.map (extend a) ∧ e = extend a v ∧
      R = T.map (extend a) ++ M.entries) ∨
    (∃ Q, M.entries = Q ++ e :: R ∧ P = L.entries.map (extend a) ++ Q) := by
  rcases Reef.split b with ⟨T₁,h,rfl⟩|⟨Q,e',k⟩
  · obtain ⟨Q,v,T,g,rfl,rfl,rfl⟩ := Crag.mapped h
    exact .inl ⟨_,_,_,g,rfl,rfl,rfl⟩
  exact .inr ⟨_,k,e'⟩


end
end FastLDMI.Weir
