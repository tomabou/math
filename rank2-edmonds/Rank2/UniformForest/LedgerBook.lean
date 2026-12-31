import Rank2.UniformForest.Arrow
import Rank2.UniformForest.Polling

/-! The old crossing records are consumed by a single concrete sweep.
Its label table is returned in physical order. -/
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

open Run

variable {x : A K}



structure Ledger (book : Archive O) where
  entries : Entries book
  routes : List (Arrow m p)
  order : routes = (serial book.itemKey).map (Arrow.pack book)
  bound : Fintype.card (Archive.Items book) ≤ m

namespace Ledger

theorem supplied (a : Ledger book) (H : Tracks O Y) (hd : Describes D Y) :
    Post (Arrow.supply D a.routes) (154*m+6) 0
      (Arrow.Described H book (winnersOf book H)) := by
  rw [a.order]
  refine (Arrow.supplied hd H book (serial book.itemKey)).mono ?_ le_rfl
  rw [serial_length]
  have := a.bound
  omega

@[macro_inline] def distribute (a : Ledger book) (H : Tracks O Y) (hd : Describes D Y)
    (A : Wire) (c : ℕ) :
    Marks (book.outgoing (A:=A) H)
      (fun _ : Rays (selected book H) => selected book H) c (154*m+6) where
  run _ _ :=
    let u := Arrow.supply D a.routes
    ⟨⟨u.val,(a.supplied H hd).val⟩,u.work,u.peak⟩

  ok := by
    intro K _ _ N h x y hx
    have hv := a.supplied H hd
    obtain ⟨w,hw⟩ := send_routes h x H book a.bound
    refine ⟨w,?_,?_⟩
    · simpa only [Nat.eq_zero_of_le_zero hv.peak] using hw
    · have := rate_large (N+w)
      exact (hv.work.trans (Nat.le_add_left _ (c*w))).trans
        (Nat.le_mul_of_pos_right _ (by omega))
  same _ _ _ := ⟨rfl,rfl⟩

end Ledger
end Queue
end Rank2.UniformForest
