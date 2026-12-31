import Rank2.Forest.BristleReady
import Rank2.Forest.ColumnSheet

/-! In the medium regime, requests for supplementary columns are
coalesced immediately after elimination. Use these actual output
labels as the column type of each call to the delayed reader. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical


namespace Bristle
open Thin Internal Space Canvas ColumnSheet Meso.Cache Meso.Delay

variable {m n p k a : ℕ} {I K : Type} [Fintype I] [Field K] [DecidableEq K]
    {A : Wire} {Y : Memory m p} {e : I → Line m} {r : Index Y} {U : Matrix I (Line m) K}

def layout (r : Index Y) : Layout Y := fun j => needs Y (cols r j)

def prepare (r : Index Y) : Select A (Layout Y) :=
  Flow.collect fun j => ColumnSheet.requests Y (r j).2

theorem prepared (g : Gauge K) (x : A K) (hr : Certified Y k e U r) :
    Selects g (prepare r) x (fun a => a = layout r)
      (ColumnSheet.price m (Fintype.card I)) 0 := by
  have ht := Selects.collect (F:=fun j => ColumnSheet.requests Y (r j).2)
    (U:=fun j a => a = layout r j)
    (v:=fun j => 28*width m*Fintype.card (Fin (r j).1))
    (fun j => ColumnSheet.requests_ok g x Y (r j).2)
  refine (ht.change fun _ h => funext h).weaken ?_ le_rfl
  have hs := (Finset.sum_le_sum (fun i _ => hr.bound i)).trans (total_bound _ _ Y.cover.apart)
  simp only [Fintype.card_fin,←Finset.mul_sum,ColumnSheet.price]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 28 ≤ 30)) hs

abbrev Strip (W : Layout Y) (j : Y.nodes) :=
  Mat ↥(lines (Y.forest.set j)) ↥(W j)

abbrev Catalog (W : Layout Y) :=
  Vault (fun _ => Unit) (Strip W) Finset.univ.toList

def fetch (q : Handler m n p a) (W : Layout Y) (S : Finset Y.nodes) (j : Y.nodes) :
    Flow (Held m n p a) (fun _ : Unit => Strip W j) :=
  if j ∈ S then
    .send () (q.part (4*count (Y.forest.set j)) _ _ Subtype.val Subtype.val)
  else
    .send () (matrix fun _ _ => .lit false)

def load (q : Handler m n p a) (W : Layout Y) (S : Finset Y.nodes) :
    Flow (Held m n p a) (fun s : Catalog W => s.wire) :=
  Flow.vault (L := fun _ => Unit) (V := Strip W) (fetch q W S) Finset.univ.toList

def fromTable (W : Layout Y) (s : Catalog W) (z : Code A s.wire) (j : Y.nodes) :
    Bank A (Line m) (Line m) :=
  let b := (s.get j (by simp)).2
  fun i l =>
    if hi : i ∈ lines (Y.forest.set j) then
      if hl : l ∈ W j then
        Code.get (.seq z b) ⟨i,hi⟩ ⟨l,hl⟩
      else .lit false
    else .lit false

def packedShelves (r : Index Y) (W : Layout Y) (s : Catalog W)
    (z : Code A s.wire) (y : Code A (Forecast.Rows m))
    (j : Y.nodes) : Shelf A m :=
  { keys := Fin (r j).1
    finite := inferInstance
    column := (r j).2
    order := Fin.val
    bank := fun i t => Forecast.project Y.cover (fromTable W s z j) y i ((r j).2 t) }

theorem load_eq (q : Handler m n p a) (r : Index Y) (S : Finset Y.nodes) :
    load q (layout r) S = readOn q r S := rfl

theorem shelves_eq (r : Index Y) (s : Cabinet r)
    (z : Code A s.wire) (y : Code A (Forecast.Rows m)) :
    packedShelves r (layout r) s z y = shelves s z y := rfl

end Bristle
end Rank2.Forest
