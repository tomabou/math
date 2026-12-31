import Rank2.UniformForest.Ports
import Rank2.UniformForest.Switch

/-! Dense crossing tests. Each active row/column pair uses its own
ascending local streams. The table holds only the two physical lines. -/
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

variable {z₂ : Bank A (Line m) (Line m)}


@[macro_inline] def test (l : Layout Y) (x y : Ref Y)
    (r : ∀ i j, EC (z₂ i j) c w) (a : ∀ i, EC (a₁ i ()) c k)
    (hc : k+w+16 ≤ c) :
    Marks (Archive.place Y a₁ z₂ x.idx y.idx) id c 1 := by
  unfold Archive.place
  refine Marks.whenTrue (t:=decide (x.root = y.root)) (fun he => ?_) (fun hn => ?_)
  · rw [ite_eq_left ((x.same y).mp (of_decide_eq_true he))]
    exact Marks.atom none rfl le_rfl
  rw [ite_eq_right (mt ((x.same y).mpr) (mt decide_eq_true hn))]
  rw [←l.pivot_eq]
  exact Stream.grid (l.lines_sorted x) (l.lines_sorted y)
    (fun i => residual r a (by omega) (l.pivot x) (coordinate i.1) (coordinate i.2))
    (by omega)

abbrev Label (m : ℕ) := Option (Line m × Line m)

@[macro_inline] def write (i : Grid Y) (x : Option (Archive.Position Y i.1 i.2)) : Label m :=
  x.map fun t => (coordinate t.1, coordinate t.2)

theorem coord_inj : Function.Injective (coordinate (B:=B)) := by
  intro i j h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun x : Line m => x.2) h)

theorem one_to_one (i : Grid Y) : Function.Injective (write i) := by
  intro x y h
  cases x <;> cases y <;> simp [write] at h ⊢
  exact Prod.ext (coord_inj h.1) (coord_inj h.2)

abbrev Positions (Y : Memory m p) :=
  Parallel.Contents (slot Y) write (none : Label m)

noncomputable def positions (x : Positions Y) : Archive.Positions Y :=
  fun i j => x.read (i,j)

@[macro_inline] def all (l : Layout Y)
    (r : ∀ i j, EC (z₂ i j) c w) (a : ∀ i, EC (a₁ i ()) c k)
    (hc : k+w+16 ≤ c) :
    Marks (Archive.listAll Y a₁ z₂) positions c ((m*m)*3+1+1+1) := by
  unfold Archive.listAll
  let t : Parallel.Tile (fun i : Grid Y => Archive.place Y a₁ z₂ i.1 i.2)
      (atPair l) c 1 :=
    fun j hj => test l (left l j hj) (right l j hj) r a hc
  let v := Parallel.tiles one_to_one none t (present l) (stored l)
  exact v.collect.chain (g:=fun d => Flow.label (fun i j => d (i,j))) (see:=positions) (fun u => Marks.atom u rfl le_rfl)

end Ports
end Queue
end Rank2.UniformForest
