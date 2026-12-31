import Rank2.OnlineLoop.Fuel
import Rank2.UniformForest.GuestBack

/-! Allocate the initial row mask and account for both empty index
headers in a fresh lane.  The logical lane itself is erased. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}

open Exterior UniformDense

def blank (m : ℕ) : Run (Vector Bool m) :=
  let z := fill (n:=m) (fun _ => Run.step false 2)
  .step z.val (z.work+2*(OnlineRename.init 0).work+128)

theorem blank_ok (m : ℕ) :
    Post (blank m) (200000*(m+1)) 0 (fun z => ∀ i, z.get i = false) := by
  have hz := fill_ok (n:=m) (f:=fun _ => Run.step false 2) (w:=2) (b:=0)
    (P:=fun _ t => t = false) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  have he := (OnlineRename.init_ok 0).work
  have hc : OnlineRename.cost 0 = 65536 := by decide
  rw [hc] at he
  refine ⟨hz.val,?_,le_rfl⟩
  have hw := hz.work
  unfold fillW at hw
  change (fill (n:=m) fun _ => Run.step false 2).work+2*(OnlineRename.init 0).work+128 ≤ _
  omega

def checkIn (y : BerthData m p) (u : OnlineStart.Seed n y.view)
    (z : Vector Bool m) (hz : ∀ i, z.get i = false) : Guest m p where
  lane := Guard.wrap u.view
  card := Eq.mp (congrArg Resident (Guard.spec_wrap u.view).symm) (installSeed u z hz)

theorem checkIn_eq (y : BerthData m p) (u : OnlineStart.Seed n y.view)
    (z : Vector Bool m) (hz : ∀ i, z.get i = false) :
    (checkIn y u z hz).lane.spec = u.view :=
  Guard.spec_wrap u.view

variable {N : Guard (Tail d n m p)}

@[macro_inline] def resetPass (r : Pass T j v w) (h : Next N.spec v b)
    (y : BerthData m p) (u : OnlineStart.Seed n y.view) :
    FF' (Loop.pass u.view T j N.spec) (Option.map State.model)
      v (w+b+200000*(m+1)+1) :=
  let z := blank m
  have hz := blank_ok m
  FF'.charge z (b:=200000*(m+1)) ⟨hz.work,rfl⟩ <|
    Eq.mp (congrArg
      (fun s => FF' (Loop.pass s T j N.spec) (Option.map State.model) v (w+b))
      (checkIn_eq y u z.val hz.val)) (r N b h (checkIn y u z.val hz.val))

end Rank2.OnlineLoop
