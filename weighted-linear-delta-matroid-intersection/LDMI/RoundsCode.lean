import LDMI.SearchCode

/-! Costed global intervals and regeneration. The latter runs one
counted loop over all old labels, not one loop per label. -/
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V) [Fintype V]

abbrev Global (V K W : Type) := V × Frame V × Desk V K W

def interval (large : Periods m.dims V) : Prog m 4 645000
    (fun x : Global V K W => v.sweep.interval x.1 x.2.1 x.2.2) := by
  let Γ := Global V K W
  let T := Round V K W
  let D := Desk V K W
  let A := Decision V K W
  let z := arg m Γ
  let e := arg m ((Γ × T × ℕ) × D)
  let left := (e.fst.fst.fst.pair
    (e.fst.fst.snd.fst.pair ((allSite m _ V).pair e.snd))).seq (play v)
  let right := (Prog.last m (Γ × T × ℕ) A).right D
  let step := (Prog.last m Γ (T × ℕ)).fst.casesSum left right
  let start := z.snd.snd.left A
  let result := start.down step (6 * Fintype.card V + 3) large.globalRounds v.round
  exact (result.casesSum (no m (Γ × D) (State V K W × Finset V)) (Prog.last m Γ A)).fit _ _

def job : Prog m 2 650
    (fun x : V × Desk V K W × Finset V => v.sweep.job x.1 x.2.1 x.2.2) := by
  let Γ := V × Desk V K W × Finset V
  let z := arg m Γ
  let e := arg m ((Γ × V) × V)
  let J := e.fst.fst.snd.snd
  let H := e.fst.fst.snd.fst.fst.dual.inside.get v e.fst.snd
  let small := ((e.snd.mem v J).imp (e.snd.mem v H).neg).all v
  let pick := ((Prog.last m Γ V).mem v (z.up V).snd.snd).and small
  let h := pick.lookup v z.fst
    (fun x h => h ∈ x.2.2 ∧ ∀ i ∈ x.2.2, i ∉ x.2.1.1.d.inside h)
    (fun _ _ => Iff.rfl)
  exact (z.snd.fst.pair (z.snd.snd.pair h)).fit _ _

abbrev Rebuild (V K W : Type) := V × Frame V × Job V K W

def rebuildStep : Prog m 3 650000
    (fun x : Rebuild V K W => v.sweep.rebuildStep x.1 x.2.1 0 x.2.2) := by
  let Γ := Rebuild V K W
  let D := Desk V K W
  let z := arg m Γ
  let s := z.snd.snd
  let h := s.snd.snd
  let test := h.mem v s.snd.fst
  let act := (z.fst.pair (z.snd.fst.pair (h.inner.pair s.fst))).seq (play v)
  let e := arg m (Γ × D)
  let J := e.fst.snd.snd.snd.fst
  let i := e.fst.snd.snd.snd.snd
  let R := e.snd.fst
  let positive := (nil m _).ltW (R.dual.q.get v i)
  let next := e.snd.pair (J.pair i)
  let release := (R.pair (e.fst.snd.fst.pair i)).seq (expand v)
  let new := (e.fst.fst.pair ((release.pair e.snd.snd).pair (J.erase v i))).seq (job v)
  let left := positive.ite next new
  let res := act.splitSum left (s.up (Decision V K W))
  refine ((test.ite res s).fit _ _).congr fun x => ?_
  simp only [Sweep.rebuildStep]
  cases v.sweep.play x.1 x.2.1 (.inner x.2.2.2.2) x.2.2.1 <;> rfl

def rebuild (large : Periods m.dims V) :
    Prog m 4 655000 (fun x : V × Frame V × State V K W => v.sweep.rebuild x.1 x.2.1 x.2.2) := by
  let Γ := V × Frame V × State V K W
  let z := arg m Γ
  let r := z.snd.snd
  let initial := (z.fst.pair ((r.pair (points v Γ)).pair r.dual.cuts)).seq (job v)
  let e := arg m (Γ × Job V K W × ℕ)
  let step := (e.fst.fst.pair (e.fst.snd.fst.pair e.snd.fst)).seq (rebuildStep v)
  let result := initial.down step (5 * Fintype.card V + 3) large.internalRounds v.job
  exact result.fst.fit _ _

end LDMI.Compile
