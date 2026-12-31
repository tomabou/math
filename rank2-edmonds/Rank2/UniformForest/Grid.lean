import Rank2.UniformForest.Pool

/-! Evaluate the first nonzero projected cell using two constant-time
ordered selectors. Unvisited suffixes are left unmaterialized. -/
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


namespace Stream
variable {s : Stream I} {t : Stream J}

theorem fin_sorted (n : ℕ) : Sorted ⟨n,id⟩ (Fin.val (n:=n)) :=
  ⟨fun _ _ h => h,Function.surjective_id⟩

section
variable [Fintype I] [Fintype J] {l : I × J → Code A Scalar}

@[macro_inline] def grid (hr : s.Sorted iOrder) (hs : t.Sorted jOrder)
    (v : ∀ i, EC (l i) c b) (hc : b+16 ≤ c) :
    Marks (examineGrid iOrder jOrder l) id c 1 := by
  rw [examineGrid,← hr.serial_eq,← hs.serial_eq,←items_plane]
  exact (s.plane t).first (b:=0) (fun i => EC.cond ((v i).isZero (by omega))
    (fun _ => EC.flag false (by omega)) (fun _ => EC.flag true (by omega)) (by omega)) (by omega)

end
end Stream

end Queue
end Rank2.UniformForest
