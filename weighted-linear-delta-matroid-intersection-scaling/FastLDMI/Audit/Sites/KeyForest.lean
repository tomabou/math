import FastLDMI.Audit.Sites.KeyPlant

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}


open Arms.TJ
variable [DecidableEq K] {A : Label V K} {D : Finset V} {bit : V → Bool}
    {u : V → V} {P : List (Card V K)} {N : List (Bundle V K)}
    {W : List (Channel V K)} {z : Audit.Sparse.Buffer V}

theorem forest_keys (z : Audit.Sparse.Buffer V) (b : ∀ i, bit i = true ↔ i ∈ D)
    (v : Cards P) (q : ForestRows h B k D u (labels P) N m) :
    ∃ W, ForestKeys z h B k D bit u P W m ∧ bundles W = N ∧ Channels W := by
  induction P generalizing N m with
  | nil =>
    cases q
    exact ⟨_,.nil,rfl,by simp [Channels]⟩
  | cons X P ih =>
    obtain ⟨a,t⟩ := List.forall_mem_cons.mp v
    cases q with
    | cons x y =>
      obtain ⟨W,r,rfl,g⟩ := ih t y
      exact ⟨_,.cons (plant_keys z b x _ a.shows) r,rfl,List.forall_mem_cons.mpr ⟨a,g⟩⟩

theorem forest_forget (b : ∀ i, bit i = true ↔ i ∈ D) (v : Cards P)
    (q : ForestKeys z h B k D bit u P W m) :
    ForestRows h B k D u (labels P) (bundles W) m ∧ Channels W := by
  induction P generalizing W m with
  | nil =>
    cases q
    exact ⟨.nil,by simp [Channels]⟩
  | cons X P ih =>
    obtain ⟨a,t⟩ := List.forall_mem_cons.mp v
    cases q with
    | cons x y =>
      obtain ⟨r,g⟩ := ih t y
      exact ⟨.cons (plant_forget b x a.shows) r,List.forall_mem_cons.mpr ⟨a,g⟩⟩

end FastLDMI.Audit.Sites
