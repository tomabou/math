import Rank2.UniformForest.Chart
import Rank2.UniformForest.Option

/-! The first two panels of a scan. Both stop on their first
nonzero entry. Temporary lookups need no prebuilt list of pairs. -/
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


variable [Fintype I] {z₁ : Bank A (Line m) I}
    {x : Bank A (Fin n) I} {l₀ : Bank A (Fin n) (Line m)}

abbrev Entry (Y : Memory m p) := Fin 2 × Notice Y

noncomputable def Entry.view (t : Entry Y) : Ticket Y := (t.1,t.2.view)

@[macro_inline] def badge (v : Bool) (a : Memo (Fin p) E B) : Badge m p :=
  ⟨a.u,a.v,Board.port v a.full.c⟩

@[macro_inline] def outer (v : Bool) (W : Fin m → Bool) (a : Memo (Fin p) E B) :
    Badge m p :=
  ⟨a.u,a.v,Board.port v (if W a.v then a.part.c else a.full.c)⟩

namespace Chart

@[macro_inline] def search (t : Chart s c b) (a : Columns e)
    (f : ∀ i j, EC (l₀ i j) c k) (h : ∀ i j, EC (x i j) c w)
    (hc : 2*b+k+w+528 ≤ c) :
    FF (s.search l₀ e x) c 24 := by
  unfold Sight.search
  refine (Stream.grid (iOrder:=Online.Address.key) (Stream.fin_sorted n) a.order
    (l:=fun r : Fin n × I => x r.1 r.2) (fun r => h _ _) (by omega)).play.bind
    (b':=21) ?_
  intro a₀
  refine FF'.byOption a₀ (fun ha => ?_) (fun r ha => ?_)
  · rw [ha]
    exact (FF'.label (view:=id) none).pad
  · rw [ha]
    simp only [id_eq,Sight.origin,←a.correct]
    exact (t.ask (f:=fun _ => l₀ r.1) (f r.1) (by omega) (a.value r.2)).bind (b':=2)
      fun y => FF'.label (view:=id) (some (r.1, badge false y.memo))

@[macro_inline] def visit (t : Chart s c b) (a : Columns e)
    (h : ∀ i j, EC (z₁ i j) c w) (hc : 2*b+w+528 ≤ c) (i : Fin m) :
    FF' (Archive.visit s e z₁ i) (Option.map Entry.view) c 24 := by
  unfold Archive.visit
  refine (Stream.grid (Stream.fin_sorted 2) a.order
    (l:=fun j : Fin 2 × I => z₁ (i,j.1) j.2) (fun j => h _ _) (by omega)).play.bind
    (b':=21) ?_
  intro a₀
  refine FF'.byOption a₀ (fun ha => ?_) (fun r ha => ?_)
  · rw [ha]
    exact (FF'.label (view:=Option.map Entry.view) none).pad
  · rw [ha]
    simp only [id_eq,←a.correct]
    exact (t.atRow (by omega) (i,r.1) (a.value r.2)).bind (b':=2)
      fun y => FF'.label (view:=Option.map Entry.view) (some (r.1,y))

end Chart
end Queue
end Rank2.UniformForest
