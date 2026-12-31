import Rank2.UniformForest.Resident
import Rank2.OnlineStart.Seed
set_option autoImplicit false
namespace Rank2.OnlineLoop
open Online Forest Epoch UniformForest UniformForest.Interior Queue OnlineRename

private def empty (m : ℕ) : Columns (Fin.elim0 : Fin 0 → Line m) where
  slots := ⟨0,id⟩
  order := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  value := Fin.elim0
  correct _ := rfl

variable {m n p : ℕ} {B : Berth m p}

@[macro_inline] def installSeed (r : OnlineStart.Seed n B)
    (z : Bits m) (h : ∀ i, z.get i = false) :
    Resident (Start.lane r.log.spec) where
  files := r.files
  origin := ⟨r.files.known.layout,z,by
    intro i
    rw [h]
    exact ⟨fun he => (by cases he),fun he => (Finset.notMem_empty _ he).elim⟩,0,rfl⟩
  depth := 0
  held := rfl
  rows := (init 0).val
  cols := (init 0).val
  column := empty m
  finalMap := Fin.elim0
  finalOK := rfl
  ready := OnlineStrips.Ready.blank _ _
  cloth := .prod Flag Flag
  clothOK := rfl
  leftFee := init_fee 0
  rightFee := init_fee 0
  leftSpan := Nat.zero_le _
  rightSpan := Nat.zero_le _
  first := (Fintype.card_fin 0).le.trans (Nat.zero_le _)
  second := (Fintype.card_fin 0).le.trans (Nat.zero_le _)
  checked := Nat.zero_le _

def guestBack (r : OnlineStart.Seed n B) (y : Exterior.BerthData m p) (_ : y.view = B) :
    Resident (Start.lane r.log.spec) :=
  installSeed r (Vector.replicate m false) (by intro i;change (Vector.replicate m false)[i.val] = _; simp)

end Rank2.OnlineLoop

