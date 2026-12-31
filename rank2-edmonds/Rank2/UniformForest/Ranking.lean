import Rank2.UniformForest.Tokens
import Rank2.UniformForest.Itinerary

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

@[macro_inline] def ranked (v : Layout Y) : List (Ref Y) :=
  ((sortRun v.bag).val.attachWith (fun a => v.occupied a.2 = true) v.member).map
    (fun a => v.ofRoot a.val.2 a.property)

theorem ranking (v : Layout Y) :
    v.ranked.map Ref.idx = seats Y := by
  apply (List.map_injective_iff.mpr (distinct_roots Y))
  rw [ranked,List.map_map,List.map_map]
  have he (a : {t : Token m // v.occupied t.2 = true}) :
      atRoot Y (v.ofRoot a.val.2 a.property).idx = a.val.2 :=
    (v.ofRoot _ _).ok.symm
  have hh := List.attachWith_map_val (l:=(sortRun v.bag).val) (f:=Prod.snd) v.member
  change List.map (fun a : {t : Token m // v.occupied t.2 = true} => atRoot Y (v.ofRoot a.val.2 a.property).idx) _ = _
  simp_rw [he]
  rw [hh,v.sorted_tokens,List.map_map]
  rfl

@[noinline] def outside (g : Vote m p) (i : Fin m) :=
  (g.outside.get i).isSome

@[noinline] def beforeAny (g : Vote m p) (root : Fin m → Bool) :=
  (List.finRange m).any fun i =>
    (g.starts.get i).isSome || (root i && outside g i)

theorem found_early (g : Vote m p) (v : Layout Y) :
    beforeAny g v.occupied = true ↔
      (g.view Y).starts.Nonempty ∨ (g.view Y).outside.Nonempty := by
  simp [beforeAny,List.any_eq_true,Vote.view,Reserve.vote,Reserve.positive,Finset.Nonempty]
  constructor
  · rintro ⟨i,h|⟨hi,h⟩⟩
    · exact .inl ⟨i,h⟩
    obtain ⟨j,hj⟩ := (v.occupied_iff i).mp hi
    exact .inr ⟨j,by rw [show atRoot Y j = i from hj];exact h⟩
  rintro (⟨i,h⟩|⟨j,h⟩)
  · exact ⟨i,.inl h⟩
  exact ⟨atRoot Y j,.inr ⟨v.here j,h⟩⟩

end Layout
end Queue
end Rank2.UniformForest
