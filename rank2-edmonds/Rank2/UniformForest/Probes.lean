import Rank2.UniformForest.Slope

/-! Ordered probes on a verified pair. A mark stores only its constant
number of fields, even when the masks indexing the memo are logical. -/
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


def codes : Stream Pick := ⟨picks.length,picks.get⟩

theorem code_list : codes.items = picks := by
  simp [codes,Stream.items]

@[macro_inline] def issueOne (v : Reader a.read c b) (hc : 528 ≤ c)
    (d : Trio (Fin p)) (i j : Fin m) :
    FF (PairScan.one a d i j) c 5 := by
  unfold PairScan.one
  rw [← code_list]
  refine (codes.choose (f:=fun p => a.flag (target (mark d i j p))) (b:=512)
    (fun k => ?_) hc).bind (b':=2) fun t => FF'.label (view:=id) (mark d i j t)
  let s := target (mark d i j k)
  exact UniformForest.charge
    (Reader.nonzero (v.sum (localExpr Sample.vector s.c s.i s.j s.tag))
      (by omega)) 512

@[macro_inline] def masked (v : Reader a.read c b) (r : Fin m → Bool)
    (hr : ∀ i, r i = B i) :
    Reader (PairScan.masked a B).read c b where
  slot k := by
    rcases k with ⟨i,j⟩|⟨i,j⟩|j
    · exact v.slot (.core i j)
    · exact v.slot (.terminal i j)
    · change EC (if B j.1 then a.a () j else .lit false) c b
      rw [← hr]
      split
      · exact v.slot (.frozen j)
      · exact (EC.lit false (by have := v.room;omega)).mono le_rfl (Nat.zero_le _)
  room := v.room

@[noinline] def allTrue (x y z : Bool) := x && y && z

@[macro_inline] def issueTwo (v : Reader a.read c b) (hc : 528 ≤ c)
    (r s : Fin m → Bool) (hr : ∀ i, r i = B i) (hs : ∀ i, s i = E i)
    (G : Guide m (Fin p)) :
    FF (PairScan.two E B a G) c 14 := by
  unfold PairScan.two
  refine FF'.byTag (allTrue (r G.i) (s G.i) (s G.j))
    (by simp [allTrue,hr,hs,and_assoc]) (fun he => ?_) (fun _ => FF'.fail.pad)
  exact (issueOne v hc G.probes G.i G.j).bind (b':=8) fun f =>
    (issueOne (masked v r hr) hc G.probes G.i G.j).bind (b':=2) fun p =>
      FF'.label (view:=id) (Memo.mk G.i G.j he.1 he.2.1 he.2.2 f p)

end Queue
end Rank2.UniformForest
