import WLMI.Distances.PortalRenew

/-! # A complete factored price phase, before any pivot -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Portal
open Function Near Layer Three
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d h k l N : ℕ}
  {i j u v : Fin n} {e f : Fin (n+n)} {s t : Key}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}
  {U : Half.Part K n (n+n) d} {w : Wt (n+n)} {p : Prices n}
  {z : Tree n (n+n)}

open LV Model Model.Build
variable [DecidableEq K]

abbrev Opening (K : Type) (n d : ℕ) := Header n × Half.Part K n (n+n) d × Wt (n+n)

def initialCode : Build K (fun z : Opening K n d =>
    (z.1.labs,z.2.1,z.2.2,z.1.2.1)) 100 := by
  apply Build.limit
  · unfold Header.labs; scalar
  · decide

def middleCode : Build K (fun z : Opening K n d × Prices n =>
    (z.1.1,z.1.2.1,z.2)) 50 := by
  apply Build.limit
  · scalar
  · decide

def run (G : Gear n N h k) (d l : ℕ) : Jet K (Opening K n d) (Header n) :=
  (((solve G d l).input initialCode).carry.applyB middleCode).link (restart G d l)

def time (n d h l k : ℕ) := 100+solveFee n d h l k+3+2+50+startFee n d h l+7
def error (n N : ℕ) := risk n N+(n+n)*(2*n)

variable (G : Gear n N h k) {a b : ℕ} (H : Fast.TreeCost K (Fin n) n a b)

theorem run_ok {v : Config K n (n+n)} (ho : Ordered D (partition K n) w v)
    (g : Fits v.tab U) {R : Finset (Fin (n+n))} (hc : Common D (partition K n) R)
    (hr : R.card = n) (hf : 0 < defect v.tab) :
    (run G d l).Gives l (head v,U,w) (error n N) (time n d h l k)
      (fun y => y = head (openPhase H w v)) := by
  let xy := adjust H v.tab w v.X v.Y
  have ha := solve_ok (l := l) (p := (v.X,v.Y)) G H ho.closed.valid g
    ho.feasible.nonneg hc hr hf
  have hb := Jet.Gives.input (x := (head v,U,w)) initialCode ha
  have hg := Jet.Gives.applyB (Q := fun y => y = (head v,U,xy)) middleCode hb.carry
    (by rintro ⟨_,_⟩ ⟨rfl,rfl⟩; rfl)
  apply Jet.Gives.link hg
  rintro _ rfl
  exact restart_ok G ho.closed.valid g xy

theorem time_le :
    time n d h l k ≤ 6000000*(n+1)*(d+1)*Half.logs h l k := by
  have ha := solve_bound (n := n) (d := d) (h := h) (l := l) (k := k)
  unfold time startFee Half.renewFee unitFee restoreFee patchFee refreshFee
  unfold Half.logs at ha ⊢
  ring_nf at ha ⊢; omega

@[simp] theorem tape : (run (K := K) G d l).cost = (bits N l).cost+(bits N l).cost+1 := rfl

end WLMI.Portal
