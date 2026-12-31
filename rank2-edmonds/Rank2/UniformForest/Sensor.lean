import Rank2.UniformForest.Tickets

/-! Access the prediction row on the current component and test
one local discrepancy over at most three coordinates. -/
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



@[macro_inline] def predict (h : EC u c b) (hb : b+2 ≤ c)
    (g : Fin m → Bool) (a : Line m) :
    EC (Memory.predictor u g () a) c 0 := by
  unfold Memory.predictor
  split
  · exact (h.atIdx a.1 (by omega)).atIdx a.2 (by omega)
  · exact EC.lit false (by omega)

@[macro_inline] def sample (t : Reader q c b) (h : EC u c w) (hc : w+2 ≤ c)
    (g : Fin m → Bool) : Reader (Memory.sample q u g).read c b where
  slot k := by
    rcases k with ⟨i,j⟩|⟨i,j⟩|j
    · exact t.slot (.core i j)
    · exact t.slot (.terminal i (.inl j))
    · exact (predict h hc g j).mono le_rfl (Nat.zero_le _)
  room := t.room

@[macro_inline] def equip (t : Reader q c b) (h : EC u c w) (hc : w+2 ≤ c)
    {g : Fin m → Bool} (hg : ∀ i, g i = B i) :
    Reader (Memory.sample q u B).read c b :=
  Eq.mp (congrArg (fun d => Reader (Memory.sample q u d).read c b) (funext hg))
    (sample t h hc g)

@[macro_inline] def test (t : Reader z.read c b) (s : Target m (Fin p)) :
    EC (z.flag s) c 512 :=
  UniformForest.charge
    (Reader.nonzero (t.sum (localExpr Sample.vector s.c s.i s.j s.tag))
      (by have := t.room;omega)) 512

end Queue
end Rank2.UniformForest
