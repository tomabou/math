import Rank2.UniformForest.Find
import Rank2.Forest.QueueTarget

/-! A pure selector can unpack auxiliary tables and then restore the
original input. This covers the admitted-mask and scatter programs. -/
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


open Bfs.Device GroupWrite

theorem keep {W : Wire} {P : Code A W}
    {F : Select (Both A W) I} {e : W K} {r : I}
    (view : I → J)
    (hp : Reads h P x e) (hf : Neutral h F (x,e) r) :
    Neutral h (Flow.keep P (F.bind fun i => .send (view i) .fst)) x (view r) := by
  let v : Both A W K := (x,e)
  obtain ⟨_,ht⟩ := hf
  have hs : Trace h (.send (view r) (V:=fun _ => A) Code.fst) v 0 0 (.send (view r) x) :=
    Trace.send (V:=fun _ => A) h v (view r) Code.fst
  have hh := ht.bind (q:=fun t => Flow.send (view t) (V:=fun _ => A) Code.fst) hs
  have he : (Code.pair .arg P |>.run h x).val = v := by
    simp only [Code.run,Run.pure,Run.bind,hp.1,v]
  change Trace h _ v _ _ _ at hh
  rw [← he] at hh
  have hr := Trace.after (a:=x) (Code.pair .arg P) hh
  exact ⟨_,by
    simpa only [Forest.Flow.keep,Code.run,Run.pure,Run.bind,hp.2,Nat.max_zero] using hr⟩


theorem filter {e : I → Bool} {P : I → Code A Flag} (t : List I)
    (hp : ∀ i, Reads h (P i) x (e i)) :
    Neutral h (QueueOrder.filter P t) x (t.filter e) := by
  induction t with
  | nil => exact .label ..
  | cons i l ih =>
    rw [QueueOrder.filter,List.filter_cons]
    refine Neutral.branch (hp i) ?_
    split
    · exact ih.bind (.label ..)
    · exact ih

theorem sizes (h : K → ℕ) (x : A K) (Y : Memory m p) :
    Reads h (GroupWrite.sizes Y) x (GroupWrite.size Y) :=
  ⟨(sizes_at h x Y).1,Nat.eq_zero_of_le_zero (sizes_at h x Y).2.2⟩

end Queue
end Rank2.UniformForest
