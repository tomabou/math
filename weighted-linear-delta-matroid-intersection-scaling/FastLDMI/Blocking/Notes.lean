import FastLDMI.Blocking.RowCode
import FastLDMI.Blocking.Tally

/-!
Attach two pivot references to every retained edge. The resulting
list has the same graph, the same multiplicity bounds and the same
payloads. Its total computation is linear in the number of edges
plus the active column mass, up to the scalar lookup bound.
-/

namespace FastLDMI.Blocking.Forest
open Sparse Sparse.Step MM Finset

abbrev Note (X I W : Type) := Branch X (W × Pair I)

def original {X I W : Type} (e : Note X I W) : Branch X W := (e.1,e.2.1)

variable {X I W K : Type} [Field K] {A : I → Prop} {B : I → X → K} {C : Columns X I}
    {L : List (Branch X W)} {S : List (Note X I W)}

structure Labelled (A : I → Prop) (B : I → X → K)
    (L : List (Branch X W)) (S : List (Note X I W)) : Prop where
  projects : S.map original = L
  basis : ∀ e ∈ S, Basis A B e.1.1 e.1.2 e.2.2

theorem Labelled.length (q : Labelled A B L S) : S.length = L.length := by
  rw [← q.projects,List.length_map]

theorem Labelled.graph (q : Labelled A B L S) : arcs S = arcs L := by
  rw [← q.projects]
  funext i j
  simp [arcs,original]

theorem Labelled.induced (q : Labelled A B L S) (h : Induced L) : Induced S := by
  intro T sub s ok
  have a : (T.map original).Sublist L := q.projects ▸ sub.map original
  rw [← List.length_map (f := original) (as := T)]
  apply h _ a s
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact ok f hf

variable [DecidableEq K]

def note (B : I → X → K) (C : Columns X I) (e : Branch X W) : Note X I W :=
  (e.1,e.2,pivots B C e.1.1 e.1.2)

theorem notes_labelled (h : Indexed A B C) (L : List (Branch X W)) :
    Labelled A B L (L.map (note B C)) where
  projects := by simp [Function.comp_def,note,original]
  basis e he := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
    exact pivots_basis h _ _

variable {n : ℕ} {a : Fin n → Prop} {M : Mat K n} {c : Cols n}

def labelRun (M : Mat K n) (c : Cols n) : List (Branch (Fin n) W) →
    Result (List (Note (Fin n) (Fin n) W))
  | [] => ⟨[],2+1⟩
  | e::L =>
    let p := pivotsRun M c e.1.1 e.1.2
    let t := labelRun M c L
    ⟨(e.1,e.2,p.value)::t.value,2+2+3+1+p.cost+1+t.cost+2+4+3⟩

theorem labelRun_aux (h : Indexed a M c) (L : List (Branch (Fin n) W)) :
    (labelRun M c L).value = L.map (note M c) ∧
    (labelRun M c L).cost ≤
      425*(1+L.length+tally L (weight fun x => (c x).1))*fee n := by
  have f := fee_ge n
  induction L with
  | nil => exact ⟨rfl,by simp [labelRun]; omega⟩
  | cons e L ih =>
    obtain ⟨vp,cp⟩ := pivotsRun_spec h e.1.1 e.1.2
    obtain ⟨vt,ct⟩ := ih
    simp only [labelRun,vp,vt,List.map_cons,note,List.length_cons,tally_cons]
    refine ⟨trivial,?_⟩
    simp only [weight,mul_add,add_mul,mul_one,mul_assoc] at cp ct ⊢
    omega

def mass {X I : Type} [Fintype X] (C : Columns X I) := ∑ x, (C x).1

theorem labelRun_spec (h : Indexed a M c) {L : List (Branch (Fin n) W)} (u : Induced L) :
    let r := labelRun M c L
    Labelled a M L r.value ∧ r.cost ≤ 425*(1+L.length+mass c)*fee n := by
  obtain ⟨v,b⟩ := labelRun_aux h L
  dsimp only
  rw [v]
  refine ⟨notes_labelled h L,b.trans ?_⟩
  unfold mass
  gcongr
  exact u.tally_le _

end FastLDMI.Blocking.Forest
