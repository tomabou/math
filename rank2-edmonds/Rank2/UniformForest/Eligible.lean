import Rank2.UniformForest.SerialPorts
import Rank2.UniformForest.PairTests
import Rank2.UniformForest.Capped
import Rank2.UniformForest.RetainCap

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


@[macro_inline] def eligible (l : Layout Y) (u : Positions Y) (i j : Fin m) :=
  allTrue (l.occupied j) (u.data.get (address i j)).isSome true

theorem eligible_at (l : Layout Y) (u : Positions Y) (i j : Y.nodes) :
    eligible l u (atRoot Y i) (atRoot Y j) = Archive.available (positions u) i j := by
  change allTrue _ (u.data.get (slot Y (i,j))).isSome true = _
  rw [Parallel.Contents.correct,l.here]
  simp [allTrue,write,Archive.available,positions]

theorem amount (l : Layout Y) (i : Y.nodes) :
    l.grouped.count (atRoot Y i) = count (Y.forest.set i) := by
  let o : Ref Y := Ref.point (atRoot Y i) i rfl
  have he : o.idx = i := Ref.idx_point ..
  exact (l.fits o).card.trans (congrArg (fun j => count (Y.forest.set j)) he)

theorem admits (l : Layout Y) (u : Positions Y) (i : Y.nodes) :
    (List.finRange m).filter (eligible l u (atRoot Y i)) =
      (Archive.sweep (positions u) i).map (atRoot Y) := by
  have hh : (List.finRange m).filter (eligible l u (atRoot Y i)) =
      ((List.finRange m).filter l.occupied).filter (eligible l u (atRoot Y i)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro j _
    simp [eligible,allTrue]
    exact fun h _ => h

  rw [hh,active_roots,List.filter_map,Archive.sweep]
  congr 1
  apply List.filter_congr
  intro j _
  exact eligible_at l u i j

@[macro_inline] def decisions (l : Layout Y) (u : Positions Y) (i : Fin m) :=
  (Capped.scan (eligible l u i)).run (l.grouped.count i)

theorem admits_iff (l : Layout Y) (u : Positions Y) (i j : Y.nodes) :
    (decisions l u (atRoot Y i)).val.get (atRoot Y j) = true ↔
    j ∈ Archive.quota (positions u) i := by
  classical
  unfold decisions Archive.quota Archive.kept
  rw [((Capped.scan _).ok _).val,amount,admits,← List.map_take,List.mem_toFinset]
  rw [List.mem_map]
  simp [(distinct_roots Y).eq_iff]

end Ports
end Queue
end Rank2.UniformForest
