import Rank2.UniformForest.Tiles
import Rank2.UniformForest.Ray
import Rank2.Forest.Construction

set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}


namespace Ports

abbrev Grid (Y : Memory m p) := Y.nodes × Y.nodes
abbrev Area (m : ℕ) := Fin (m*m)

def row (j : Area m) : Fin m := j.divNat
def col (j : Area m) : Fin m := j.modNat
def address (i j : Fin m) : Area m := finProdFinEquiv (i,j)

theorem row_address (i j : Fin m) : row (address i j) = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j))

theorem col_address (i j : Fin m) : col (address i j) = j :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,j))

theorem address_parts (k : Area m) : address (row k) (col k) = k :=
  finProdFinEquiv.apply_symm_apply k

noncomputable def slot (Y : Memory m p) : Grid Y ↪ Area m where
  toFun i := address (atRoot Y i.1) (atRoot Y i.2)
  inj' := by
    intro i j h
    have he := finProdFinEquiv.injective h
    exact Prod.ext (distinct_roots Y (congrArg Prod.fst he))
      (distinct_roots Y (congrArg Prod.snd he))

@[macro_inline] def both (v : Layout Y) (j : Area m) :=
  allTrue (v.occupied (row j)) (v.occupied (col j)) true

theorem both_iff (v : Layout Y) (j : Area m) :
    both v j = true ↔ v.occupied (row j) = true ∧ v.occupied (col j) = true := by
  simp [both,allTrue]

@[macro_inline] def left (v : Layout Y) (j : Area m) (hj : both v j) : Ref Y :=
  v.ofRoot (row j) (((both_iff v j).mp hj).1)

@[macro_inline] def right (v : Layout Y) (j : Area m) (hj : both v j) : Ref Y :=
  v.ofRoot (col j) (((both_iff v j).mp hj).2)

@[macro_inline] def atPair (v : Layout Y) (j : Area m) (hj : both v j) : Grid Y :=
  ((left v j hj).idx, (right v j hj).idx)

theorem stored (v : Layout Y) (j : Area m) (hj : both v j) :
    slot Y (atPair v j hj) = j := by
  change address (atRoot Y (left v j hj).idx) (atRoot Y (right v j hj).idx) = j
  unfold Ref.idx
  rw [←(left v j hj).ok,←(right v j hj).ok]
  exact address_parts j

theorem present (v : Layout Y) : Jobs.Occupies (slot Y) (both v) := by
  intro j
  constructor
  · intro hj
    exact ⟨_,stored v j hj⟩
  · rintro ⟨k,rfl⟩
    change both v (address (atRoot Y k.1) (atRoot Y k.2)) = true
    rw [both_iff,row_address,col_address]
    exact ⟨v.here _,v.here _⟩

end Ports
end Queue
end Rank2.UniformForest
