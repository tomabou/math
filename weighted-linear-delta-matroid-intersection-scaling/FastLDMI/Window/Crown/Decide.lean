import FastLDMI.Window.Crown.Pick
import FastLDMI.DTree.Index

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Crown
variable {V K : Type} [DecidableEq V]
  {i j h k p : V} {C H J D : Finset V} {m g : V → V} {l z : List V}
  {n u : ℕ} {v : Axis V}
variable [Field K] {q : V → ℤ} {f : V → K} {r : Option V}

def normalize (v : Axis V) (q : V → ℤ) (f : V → K) (h : V) (u : ℤ) :=
  (DTree.Index.ofAxis v).fill (0 : K) fun i =>
    ⟨if i = h ∨ q i ≤ q h + 2*u then (f h)⁻¹ * f i else 0,
    steps [.read,.read,.jump,.read,.read,.read,.read,.read,.read,
      .read,.read,.mul,.add,.jump,.jump,.read,.read,.read,.read,.read,.mul,.mul,.write]⟩

theorem normalize_ok (v : Axis V) (q : V → ℤ) (f : V → K) (h : V) (u : ℤ) :
    (normalize v q f h u).value = norm q f h u ∧
      (normalize v q f h u).cost ≤ 8+30*v.len := by
  apply DTree.Index.fill_spec (n:=23)
  · intro i; rfl
  intro i; exact le_rfl

structure Decision (V K : Type) where
  hub : V
  row : V → K
  order : List V

structure Ok (v : Axis V) (l : List V) (C H : Finset V) (m : V → V) (q : V → ℤ)
    (f : V → K) (u : ℤ) (a : Decision V K) : Prop where
  member : a.hub ∈ C
  pivots : Polar.Pivots q f a.hub
  order : a.order = OrderTape.sortBy (C \ H) l
  perm : a.order.Perm v.indices
  norm : a.row = Crown.norm q f a.hub u
  priority : Ranked a.order C m a.hub q a.row

variable [DecidableEq K]

def decideRow (v : Axis V) (l : List V) (J : Finset V) (q : V → ℤ)
    (f : V → K) (u : ℤ) (h : V) : Result (Decision V K) :=
  let x := front l J
  let k := pick q f x.value h
  let r := normalize v q f k.value u
  ⟨⟨k.value,r.value,x.value⟩,x.cost+k.cost+r.cost+steps [.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩

theorem decide_ok (t : Major C m H) (w : l.Perm v.indices) (q : V → ℤ)
    (b : f ≠ 0) (s : ∀ i, f i ≠ 0 → i ∈ C) (u : ℤ) (h : V) :
    let y := decideRow v l (C \ H) q f u h
    Ok v l C H m q f u y.value ∧ y.cost ≤ 200*(v.len+1) := by
  obtain ⟨a,i⟩ := front_spec l (C \ H)
  have p := (OrderTape.permutation l (C \ H)).trans w
  obtain ⟨k,z⟩ := pick_ok q b p h
  obtain ⟨g,e⟩ := normalize_ok v q f (pick q f (OrderTape.sortBy (C \ H) l) h).value u
  obtain ⟨x,y,r⟩ := picked t w k s u
  simp only [decideRow,a,g,steps,List.length_cons,List.length_nil]
  exact ⟨⟨x,y,rfl,p,rfl,r⟩,by have : l.length = v.len := w.length_eq; omega⟩

end Crown

end
end FastLDMI.Gliding
