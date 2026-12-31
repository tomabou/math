import Rank2.UniformForest.Ranking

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

open QueueOrder
namespace Layout
open scoped Classical

@[noinline] def free (a b : Bool) := a && !b

@[macro_inline] def remain (v : Layout Y) (g : Vote m p) (k : ℕ) (o : Ref Y) :=
  free (approved v k o.root) (outside g o.root)

theorem remain_iff (v : Layout Y) (g : Vote m p) (k : ℕ) (o : Ref Y) :
    v.remain g k o = decide (o.idx ∈ (g.view Y).eligible k) := by
  apply Bool.eq_iff_iff.mpr
  simp [remain,free,outside,o.ok,approved_at,Vote.view,Reserve.vote,Ballot.eligible,
    Reserve.positive]
  rfl

@[macro_inline] def wait (v : Layout Y) (g : Vote m p) (k : ℕ) (single : Bool) :=
  if single then
    if beforeAny g v.occupied then [] else v.ranked.filter (v.remain g k)
  else v.ranked.filter (v.remain g k)

theorem queue (v : Layout Y) (g : Vote m p) (k : ℕ) (single : Bool) :
    (v.wait g k single).map Ref.idx = itinerary (g.view Y) single k := by
  have hp : (v.ranked.filter (v.remain g k)).map Ref.idx =
      (seats Y).filter (fun i => decide (i ∈ (g.view Y).eligible k)) := by
    rw [← v.ranking,List.filter_map]
    exact congrArg (List.map Ref.idx) (congrArg (fun p => v.ranked.filter p)
      (funext (v.remain_iff g k)))
  unfold wait itinerary Ballot.pending
  cases single
  · simpa using hp
  by_cases he : (g.view Y).starts.Nonempty ∨ (g.view Y).outside.Nonempty
  · simp [he,(found_early g v).mpr he]
  simpa [he,mt (found_early g v).mp he] using hp
def allowance (m : ℕ) := 256 * limit m * m + 512*(m+1)

theorem pay (v : Layout Y) :
    (sortRun v.bag).work + 256*(m+1) ≤ allowance m := by
  have hs := (sortRun_ok v.bag).2.2.1
  have ht := Nat.mul_le_mul (Nat.mul_le_mul_left 256 (limit_mono v.nb)) v.nb
  unfold allowance
  omega

@[macro_inline] def take (v : Layout Y) (g : Vote m p) (k : ℕ) (single : Bool)
    (A : Wire) (c : ℕ) :
    Marks (plan (A:=A) (g.view Y) single k) (List.map Ref.idx) c (allowance m) where
  run _ _ := .step (v.wait g k single) (allowance m)
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨w,hw⟩ := itineraryAt h x (g.view Y) single k
    refine ⟨w,?_,?_⟩
    · change Trace _ _ _ _ 0 (.send ((v.wait g k single).map Ref.idx) _)
      rwa [v.queue]
    · have := rate_large (N+w)
      exact (Nat.le_add_left _ (c*w)).trans (Nat.le_mul_of_pos_right _ (by omega))
  same _ _ _ := ⟨rfl,rfl⟩

end Layout
end Queue
end Rank2.UniformForest
