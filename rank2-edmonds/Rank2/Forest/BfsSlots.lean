import Rank2.Forest.BfsCanonical

/-! Sparse instructions for one contraction. Every vertex has exactly
one pair of directed slots. Non-root vertices load the old tree edge.
An old root loads its single optional joining edge. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

variable {I : Type} {F : Atlas m I} {P : Plan F} {u v : Fin m}

structure Cell (m : ℕ) where
  live : Bool
  home : Fin m
  up : Fin m
  locked : Bool
  offered : Bool
  a : Fin m
  b : Fin m
  joined : Bool

abbrev Sheet (m : ℕ) := Fin m → Cell m

def record (P : Plan F) (i : I) (v : Fin m) : Cell m :=
  ⟨true,(F.tree i).root,(F.tree i).parent v,P.locked i,(P.outer i).isSome,
    ((P.outer i).getD (v,v)).1,((P.outer i).getD (v,v)).2,P.join i⟩

def quiet (v : Fin m) : Cell m := ⟨false,v,v,false,false,v,v,false⟩

/-- Reindex the old, disjoint records by their vertices. No graph
search enters this representation. -/
noncomputable def sheet (h : P.Legal) : Sheet m :=
  fun v => if hv : F.active v then record P (h.old.owner v hv) v else quiet v

theorem sheet_on (h : P.Legal) {i : I} (hv : F.set i v = true) :
    sheet h v = record P i v := by
  have he := h.old.inside i v hv
  rw [sheet,dite_eq_left he,h.old.unique (h.old.owner_mem v he) hv]

theorem sheet_off (h : P.Legal) (hv : F.active v = false) :
    sheet h v = quiet v := by simp [sheet,hv]

theorem sheet_live (h : P.Legal) (v : Fin m) : (sheet h v).live = F.active v := by
  cases hv : F.active v
  · rw [sheet_off h hv]
    rfl
  · rw [sheet_on h (h.old.owner_mem v hv)]
    rfl

def slot (z : Sheet m) (v : Fin m) : Bool × Fin m × Fin m :=
  let c := z v
  if c.home = v then (c.joined && c.offered,c.a,c.b)
  else (c.live,c.up,v)

def turn (e : Bool × Fin m × Fin m) := (e.1,e.2.2,e.2.1)

def cables (z : Sheet m) : Cables m (m+m) :=
  fun i => match finSumFinEquiv.symm i with
    | .inl v => slot z v
    | .inr v => turn (slot z v)

theorem slots (h : P.Legal) :
    (∃ t, slot (sheet h) t = (true,u,v)) ↔ P.arc u v := by
  constructor
  · rintro ⟨t,ht⟩
    cases ham : F.active t
    · simp [slot,sheet_off h ham,quiet] at ht
    let i := h.old.owner t ham
    have hi : F.set i t = true := h.old.owner_mem _ _
    by_cases he : (F.tree i).root = t
    · cases hh : P.outer i with
      | none => simp [slot,sheet_on h hi,record,he,hh] at ht
      | some w =>
        rcases w with ⟨a,b⟩
        simp [slot,sheet_on h hi,record,he,hh] at ht
        obtain ⟨hj,rfl,rfl⟩ := ht
        exact .inr ⟨i,hh,hj⟩
    · simp [slot,sheet_on h hi,record,he] at ht
      obtain ⟨hu,rfl⟩ := ht
      exact .inl ⟨i,hi,Ne.symm he,hu.symm⟩
  · rintro (⟨i,hi,hn,hu⟩|⟨i,he,hj⟩)
    · exact ⟨v,by simp [slot,sheet_on h hi,record,Ne.symm hn,hu]⟩
    · exact ⟨(F.tree i).root,by simp [slot,sheet_on h (F.tree i).mem,record,he,hj]⟩

theorem cable_iff (z : Sheet m) :
    edge (cables z) u v ↔
      (∃ t, slot z t = (true,u,v)) ∨ (∃ t, slot z t = (true,v,u)) := by
  constructor
  · rintro ⟨i,hi⟩
    unfold cables at hi
    cases he : finSumFinEquiv.symm i with
    | inl t =>
      rw [he] at hi
      exact .inl ⟨t,hi⟩
    | inr t =>
      rw [he] at hi
      change turn (slot z t) = (true,u,v) at hi
      exact .inr ⟨t,congrArg turn hi⟩
  · rintro (⟨t,ht⟩|⟨t,ht⟩)
    · exact ⟨finSumFinEquiv (.inl t),by simp [cables,ht]⟩
    · exact ⟨finSumFinEquiv (.inr t),by simp only [cables,Equiv.symm_apply_apply,ht]; rfl⟩

theorem symmetric (z : Sheet m) (u v : Fin m) (h : edge (cables z) u v) :
    edge (cables z) v u := (cable_iff _).mpr ((cable_iff _).mp h).symm

theorem relation (h : P.Legal) : edge (cables (sheet h)) = P.link := by
  funext u v
  exact propext ((cable_iff _).trans (or_congr (slots h) (slots h)))

def inspect (z : Sheet m) := Device.output (cables z)

theorem inspected (h : P.Legal) : Result P.link (inspect (sheet h)) := by
  have he := Device.result_search (symmetric (sheet h))
  rw [relation h] at he
  exact he


end Rank2.Forest.Bfs
