import Rank2.UniformForest.LedgerBook

/-! The complete projected scan from a live certificate and a service
for the supplementary column panels. -/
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

variable [Fintype I] [DecidableEq I]


@[macro_inline] def tally (A : Wire) (c : ℕ) (u : StartTable m p) (v : EndTable Y) :
    FF' (Flow.label (A:=A) (Reserve.vote Y u.val v.val))
      (Vote.view Y) c (128*m+67) := by
  have ht := packed u v
  refine FF'.pad (FF'.charge (a:=2) (b:=128*m+64) (pack u v)
    ⟨ht.work,Nat.eq_zero_of_le_zero ht.peak⟩ ?_) ?_
  · rw [← ht.val]
    exact FF'.label (view:=Vote.view Y) (pack u v).val
  · omega

@[macro_inline] def total (H : Tracks O Y) (v : Ledger book) (t : Chart s c b)
    (a : Columns e) (d : Flags Y U) (p₀ : Panels Y U R c w)
    (h : ∀ i j, EC (z₁ i j) c w) (x : ∀ i, EC (a₁ i ()) c k)
    (hc : 2*b+k+w+528 ≤ c) :
    FF' (Reserve.pollOn H book s e a₁ z₁ R U) (Vote.view Y) c (512*(m+1)) := by
  unfold Reserve.pollOn Reserve.frontsOn
  refine FF'.pad ((starts t a v.entries h (by omega)).bind (b':=360*m+92) ?_) ?_
  · intro j
    have act := (v.distribute H t.layout.valid A c).play

    refine FF'.pad (FF'.bind
      (p:=Reserve.frontsOn H book s e a₁ z₁ R U)
      (view:=Jobs.Batch.val (σ:=Reader.positions Y)) (b:=232*m+24)
      (b':=128*m+67) ?_ (fun y => tally A c j y)) (by omega)
    unfold Reserve.frontsOn
    refine FF'.pad (act.bind (b':=m*27+51*m+16) ?_) (by omega)
    intro l
    exact reports t a l d p₀ h x hc
  · omega

end Queue
end Rank2.UniformForest
