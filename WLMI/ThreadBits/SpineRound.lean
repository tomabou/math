import WLMI.ThreadBits.SpinePreserve
import WLMI.ThreadBits.RoundAt

/-! # The complete narrow round and its concrete program, including bad tapes -/
noncomputable section
namespace WLMI.ThreadBits.SpineChecks
open WLMI.History WLMI.Model WLMI.Spine WLMI.Delay WLMI.MM WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.PivotBits.Near (Advance)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n h r l a b j c : ℕ} {J : Kit K n h} {M : Motor K n r h l}
    {A : Mat K n (n+n)}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem Sound.init (hs : Sound J) (d r l : ℕ) :
    plain (tree (Spine.initCode J (r:=r) (l:=l) d).program) :=
  fork (cat (fork rfl (fork
    (cat (fork (cat rfl (cat rfl (SparseChecks.arrange rfl _))) rfl) (cat rfl hs.race.make))
    (cat (fork rfl (fork (cat rfl (SparseChecks.arrange rfl _)) rfl)) (hs.memo d r l))))
    (hs.save r l)) rfl

abbrev inputs (hm : Mirror C J) (r l : ℕ) :=
  domainOf (Twin.Proofs.WLMI.Spine.initCode C.link J J hm (Spine.bound n) (r:=r) (l:=l))

def Arrived (A : Mat K n (n+n)) (x : InitIn K n r l) (c : ℕ) :=
  Advance (Delay.start (outer_pos _) (inner_pos _) A) x.2.1.1 c

theorem Sound.round (hs : Sound J) (L : Laws C) (hm : Mirror C J)
    (t : ℕ) (hh : Ready C M (PivotBits.budget C.g n a) (Pending.cellsFee C n a b) j)
    (x : InitIn K n r l) (ha : Height.Table C.g A a)
    (hx : Arrived A x c) (hc : c+Spine.steps n ≤ b) :
    C.safe j (tree (Spine.roundCode J t M)) ((inputs hm r l).repr x) := by
  let d := Spine.bound n
  let q := Spine.steps n
  refine L.roundAt (Twin.Proofs.WLMI.Spine.stepCode C.link J J hm d t M M hh.twin) x
    (Spine.init J d x) (Runs.plain (hs.init d r l)
      (C.repr (p:=Spine.initCode J (r:=r) (l:=l) d)
        (Twin.Proofs.WLMI.Spine.initCode C.link J J hm d) x))
    (fun i y => Good A (c+q-i) y) ?_ ?_
  · exact ⟨c,hx,by change c+0 ≤ c+q-q; omega⟩
  · intro i hi y hy
    have hv : c+q-(i+1)+1 = c+q-i := by unfold q; omega
    obtain ⟨hs',ho⟩ := hs.preserve L hm d t hh (x.1,y) ha hy
      (show c+q-(i+1)+1 ≤ b by unfold q at *; omega)
    rw [hv] at ho
    refine ⟨hs',?_⟩
    intro z' he
    rw [he] at ho
    exact ho

theorem Sound.phase (hs : Sound J) (L : Laws C) (hm : Mirror C J)
    (t : ℕ) (hh : Ready C M (PivotBits.budget C.g n a) (Pending.cellsFee C n a b) j)
    (x : InitIn K n r l) (ha : Height.Table C.g A a)
    (hx : Arrived A x c) (hc : c+Spine.steps n ≤ b) :
    C.safe j (tree (Spine.phase J t M)) ((inputs hm r l).repr x) :=
  L.option (hs.round L hm t hh x ha hx hc) (fun _ => C.free rfl)
    (fun _ _ => C.free (cat rfl (hs.unpack r l)))

end WLMI.ThreadBits.SpineChecks
end
