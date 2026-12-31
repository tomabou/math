import Rank2.UniformElim.Split

/-! Every branch and repeated subprogram is included in construction.
The execution bound only needs the chosen branch. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission

variable {A : Shape} {h w n v N : ℕ}

theorem grid_work {f : Fin h → Fin w → Emit A .num} (hn : 0 < n)
    (hh : h ≤ n) (hw : w ≤ n) (hf : ∀ i j, (f i j).work ≤ 11) :
    (matrix f).work ≤ 27*(n*n) :=
  grid_bound hf (Nat.mul_le_mul hh hw) (hh.trans (Nat.le_mul_of_pos_right _ hn))
    (Nat.mul_pos hn hn)

theorem cat_work (hn : 0 < n) (hh : h+h ≤ n) (hw : w ≤ n) :
    (cat : Emit (.pair (Grid w h) (Grid w h)) _).work ≤ 27*(n*n) := by
  apply grid_work hn hw hh
  intro i j
  rw [catAt]
  split
  · exact (by decide : 5+1 ≤ 11)
  · exact (by decide : 5+2 ≤ 11)

theorem split_work (k : Kit h w) (p : Solve h w) (hn : 0 < n) (hh : h+h ≤ n) (hw : w ≤ n)
    (hk : k.ij.work ≤ v ∧ k.ii.work ≤ v ∧ k.ji.work ≤ v) :
    (split k p).work ≤ 2*p.work + 1000*(n*n) + 8*v := by
  have hi : h ≤ n := by omega
  have ht : (top : Emit (Grid (h+h) w) _).work ≤ 27*(n*n) :=
    grid_work hn hi hw (fun _ _ => by exact (by decide : 5 ≤ 11))
  have hb : (bottom : Emit (Grid (h+h) w) _).work ≤ 27*(n*n) :=
    grid_work hn hi hw (fun _ _ => by exact (by decide : 5+1 ≤ 11))
  have hd : (diff : Emit (.pair (Grid h w) (Grid h w)) _).work ≤ 27*(n*n) :=
    grid_work hn hi hw (fun _ _ => by exact le_rfl)
  have he : (diff : Emit (.pair (Grid w h) (Grid w h)) _).work ≤ 27*(n*n) :=
    grid_work hn hw hi (fun _ _ => by exact le_rfl)
  have hc := cat_work hn hh hw
  have hm := Nat.mul_pos hn hn
  simp only [split, residual, combine, merge, call, plus, seq, pair, keep, fst, snd]
  omega

theorem flip_work (p : Solve h w) (hn : 0 < n) (hh : h ≤ n) (hw : w ≤ n) :
    (flip p).work ≤ p.work + 80*(n*n) := by
  have ha : (tr : Emit (Grid h w) _).work ≤ 27*(n*n) :=
    grid_work hn hw hh (fun _ _ => by exact (by decide : 5 ≤ 11))
  have hb : (tr : Emit (Grid w h) _).work ≤ 27*(n*n) :=
    grid_work hn hh hw (fun _ _ => by exact (by decide : 5 ≤ 11))
  have hm := Nat.mul_pos hn hn
  simp only [flip, seq, pair, fst, snd]
  omega

theorem resize_work (E : Engine) (hn : 0 < n) (hh : h ≤ n) (hw : w ≤ n)
    (he : E.side ≤ n) :
    (resize h w E).work ≤ E.prog.work + 60*(n*n) := by
  have hm := Nat.mul_pos hn hn
  have ha := UniformMM.resize_work (arg : Emit (Grid h w) _) rfl
    (Nat.mul_le_mul he he) (he.trans (Nat.le_mul_of_pos_right _ hn)) hm
  have hb := UniformMM.resize_work (arg : Emit (Grid E.side E.side) _) rfl
    (Nat.mul_le_mul hw hh) (hw.trans (Nat.le_mul_of_pos_right _ hn)) hm
  simp only [resize, seq, pair, fst, snd]
  omega

end Rank2.UniformElim
