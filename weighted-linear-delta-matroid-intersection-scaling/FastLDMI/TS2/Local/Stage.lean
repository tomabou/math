import FastLDMI.TS2.Local.Skin

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Local

open Compress Projection Recursive Sparse
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C M : ℕ} {s : Slots V} {h x : V} {w : V → ℕ}
    {B β : Matrix V V K} {f : V → K} {R : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k : Fin m} {Y : Record (Fin m) K} {d : Axis V}
    {ρ : Fin l → V} {α : V ≃ Fin n} {δ : MM.Bank}
    {mix : Fin n → Fin l → K} {P : Strip.Rig (Fin m) (Labels m)}
    {u : Select.Worker m K} {permit : (Fin m → ℕ) → Prop}

variable {get : Chip.Read V K}
variable {mode : Bool} {o : Desk K} {E : ℕ} {z : Chip.Layout V K n}

theorem elaborate_ok (y : o.Valid mode N E) (r₀ : Chip.Sensor B get) (d : Axis V)
    (v : Chip.Fits s h B f w α.symm z R β) (p : allowed mode s w)
    (a : x ∈ Core s h R) (t : n ≤ N) (k : Fin z.l) :
    (elaborate o d α s x get f w z k).Ensures
      (Answer s h x w B f) (1200*E*((Rim s h).card+2)) := by
  have n₀ := (Strip.dimension α).le.trans t
  have l : z.l ≤ N := v.within.trans n₀
  have r : z.r ≤ z.l := by rw [v.tight];omega
  have g : Sparse.Map R β α z.keep z.mix := ⟨v.arms,v.kept,v.table⟩
  have b := position_time d (Strip.fin z.l) z.core k
  rw [Strip.fin_len] at b
  have time :
      2+(2+(2+(8+d.len*5+z.l*15+1+(500*E*(z.l+1)+1+7)))) ≤
        1200*E*((Rim s h).card+2) := by
    rw [←v.small]
    have x₀ := v.roof
    rw [Axis.length_eq]
    linarith only [y.space,l,n₀,Nat.mul_le_mul_left E x₀,Nat.zero_le (E*z.m)]
  unfold elaborate
  apply Pulse.Ensures.mono _ time
  apply Pulse.local_read
  apply Pulse.local_read
  apply Pulse.local_read
  apply Pulse.after_time b
  have m := position_val d (Strip.fin z.l) v.region k
  apply Pulse.Ensures.then_do (body_ok y r₀ d v.toSkeleton p m v.full g a r l t)
  intro Q u
  exact ⟨⟨z,_,Q,rfl,⟨u,m,v.side,v.roof,v.positive,v.enough⟩⟩,le_rfl⟩

end Local

end
end FastLDMI.TS2
