import WLMI.ThreadBits.SparsePreserve
import WLMI.ThreadBits.SparsePlain
import WLMI.ThreadBits.RoundAt

/-! # A complete sparse round, with no assumption about the random support tape -/
noncomputable section
namespace WLMI.ThreadBits.SparseChecks
open WLMI.History WLMI.Sparse WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits.Near (Advance)
open Pending (historyFee)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c : ℕ}
    {J : Kit K r n h l} {A B : Mat K r n}

set_option maxRecDepth 8192
set_option maxHeartbeats 350000

abbrev inputs (hm : Mirror C J) (d t : ℕ) :=
  domainOf (Twin.Proofs.WLMI.Sparse.initCode C.link J J hm d t)

abbrev jobs (hm : Mirror C J) (d t : ℕ) :=
  codomainOf (Twin.Proofs.WLMI.Sparse.initCode C.link J J hm d t)

def Arrived (A B : Mat K r n) (x : InitIn K r n l) (c : ℕ) :=
  Advance (Delay.start (outer_pos _) (inner_pos _) A) x.2.1.1 c ∧
  Advance (Delay.start (outer_pos _) (inner_pos _) B) x.2.1.2 c

theorem Sound.round (hs : Sound C J) (L : Laws C) (hm : Mirror C J)
    (t : ℕ) (F : Shapes) (x : InitIn K r n l)
    (ha : Height.Table C.g A a) (hb : Height.Table C.g B a)
    (hx : Arrived A B x c) (hc : c+Layer.limit r n ≤ b) :
    C.safe (historyFee C F r a b) (tree (Sparse.roundCode J t F))
      ((inputs hm (Layer.floor r n) t).repr x) := by
  let d := Layer.floor r n
  let q := Layer.limit r n
  let z : Job J := (encode J d t (orders J x.1.1 x.2) x.2 x.1.2.2,1,none)
  refine L.roundAt (Twin.Proofs.WLMI.Sparse.stepCode C.link J J hm d t F) x z
    (Runs.plain (hs.init d t)
      (C.repr (p:=Sparse.initCode J d t) (Twin.Proofs.WLMI.Sparse.initCode C.link J J hm d t) x))
    (fun i y => Good A B (c+q-i) y) ?_ ?_
  · exact ⟨c,hx,by change c+0 ≤ c+q-q; omega⟩
  · intro i hi y hy
    have hv : c+q-(i+1)+1 = c+q-i := by unfold q; omega
    obtain ⟨hs',ho⟩ := hs.preserve L hm d t F (x.1,y) ha hb hy
      (show c+q-(i+1)+1 ≤ b by unfold q at *; omega)
    rw [hv] at ho
    refine ⟨hs',?_⟩
    intro z' he
    rw [he] at ho
    exact ho

theorem Sound.phase (hs : Sound C J) (L : Laws C) (hm : Mirror C J)
    (t : ℕ) (F : Shapes) (x : InitIn K r n l)
    (ha : Height.Table C.g A a) (hb : Height.Table C.g B a)
    (hx : Arrived A B x c) (hc : c+Layer.limit r n ≤ b) :
    C.safe (historyFee C F r a b) (tree (Sparse.phase J t F))
      ((inputs hm (Layer.floor r n) t).repr x) :=
  L.option (hs.round L hm t F x ha hb hx hc) (fun _ => C.free rfl)
    (fun _ _ => C.free (PivotBits.TraceCheck.cat rfl hs.unpack))

end WLMI.ThreadBits.SparseChecks
end
