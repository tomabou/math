import Rank2.OnlineStrips.Occupied

/-! Choose an actual donor only after the new block is known
to be nonempty. Charge the root scan to one row of this block. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

open Frame
variable [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    [Address I] [Address T] [Listing T] [Numbered T] [Ranked T]
    {r : Renovate Y Z e q} {l : Stands A Y e} {y : Bank A I (Line m)}
    {u : Bank A (I ⊕ T) (Line m)}

structure Delivery (r : Renovate Y Z e q) (l : Stands A Y e)
    (y : Bank A I (Line m)) (u : Bank A (I ⊕ T) (Line m)) (c b : ℕ) where
  old : Layout Y
  now : Layout Z
  cols : Columns (Sum.elim e q)
  headers : Headers l c b
  before : ∀ i j, EC (y i j) c b
  current : ∀ i j, EC (u i j) c b
  rows : Fintype.card (I ⊕ T) ≤ 2*m
  span : Address.span (I ⊕ T) ≤ 16*(m+1)
  fee : Listing.fee T ≤ 16
  enough : 5*b+1600 ≤ c

noncomputable def piece (r : Renovate Y Z e q) (l : Stands A Y e)
    (y : Bank A I (Line m)) (u : Bank A (I ⊕ T) (Line m)) (j : Z.nodes) :
    Flow A (fun _ : Renovate.Names Z (Sum.elim e q) j => Renovate.Bundle Z (Sum.elim e q) j) :=
  (r.atNode j).update (Stands.readAt l (r.source j)).labels
    (Stands.readAt l (r.source j)).view y u

namespace Delivery
variable (g : Delivery r l y u c b) (j : Ref Z)

@[macro_inline] def serve (d : Range (r.atNode j.idx).Next)
    (he : 0 < Fintype.card (r.atNode j.idx).Next)
    (o : Option (Ref Y)) (ho : o.map Ref.idx = r.source j.idx) :
    FF (piece r l y u j.idx) (turns m c) 0 := by
  let t := arrangeTurn (r:=r) g.old g.now j g.cols o ho
  let w := Header.choose g.headers (by have := g.enough;omega) o ho
  exact conduct t.val t.property w.value w.correct d he g.rows g.span g.fee
    w.input g.before g.current g.enough

@[macro_inline] def useOld (d : Range (r.atNode j.idx).Next)
    (he : 0 < Fintype.card (r.atNode j.idx).Next) :
    FF (piece r l y u j.idx) (turns m c+1) 2 := by
  -- Include the two line-index ranges of length 2*m materialized
  -- at the numerical procedure boundary.
  let t := fun _ : Unit =>
    let q := Donor.choose g.old g.now j m le_rfl
    Run.step q.val (q.work+512*m)
  have ht := Donor.choose_fee g.old g.now j m le_rfl
  have hc : (t ()).work ≤ (m+1)*16384 := by
    simp only [t,Run.step,ht.1];omega
  let p := preload (P:=fun o => o.map Ref.idx = r.source j.idx) t
    (Donor.chosen g.old g.now j r.carry) hc rfl (serve g j d he)
  have hx : Paid (piece r l y u j.idx) (Fintype.card (Line m)) :=
    floor_cost _ _ he
  exact absorb p hx (by simp [Line];omega)

end Delivery
end Rank2.OnlineStrips
