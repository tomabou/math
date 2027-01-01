import FastLDMI.TS2.Local.Flow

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

theorem charge (y : o.Valid mode N E)
    (p : c + (Strip.rate C P.l+530)*M^2*P.T ≤ E*m)
    (i : l ≤ m) (j : m ≤ N) (k : n ≤ N) :
    2+(2+(2+(36+m*(45+m*76)+1+(3+1+(18+c+1+fee P o.bank K C M n l))))) ≤
      490*E*(m+1) := by
  have g := y.space
  have x := y.wide n l m k (i.trans j) j
  have b := Nat.mul_le_mul_left E (show l ≤ m from i)
  have u := Nat.mul_le_mul_right m (show m ≤ E by omega)
  have v := Nat.mul_le_mul_right m (show n ≤ E by omega)
  unfold fee
  linarith only [p,x,b,u,v,g,i,j,k,Nat.zero_le (E*m)]

theorem body_ok (y : o.Valid mode N E) (r₀ : Chip.Sensor B get) (d : Axis V)
    (a : Skeleton s h R w B f β) (p : allowed mode s w)
    (q : Function.LeftInverse π e) (b : univ.image e = Core s h R)
    (z : Sparse.Map R β α ρ mix) (r : x ∈ Core s h R)
    (i : l ≤ m) (j : m ≤ N) (t : n ≤ N) :
    (body o d α s x get f w e ρ mix π).Ensures
      (Patch.Ready s h x w B f e) (500*E*(m+1)) := by
  have u := core a.toValid q b
  obtain ⟨k,hk⟩ := u.mem.mp r
  have g : e (π x) = x := by rw [←hk,q]
  unfold body
  apply Pulse.Ensures.then_le (y.solver m ((Nat.zero_le _).trans_lt k.isLt) j)
    (m:=490*E*(m+1))
  · linarith only [y.space,Nat.zero_le N,Nat.zero_le (E*m)]
  rintro params ⟨c,C,M,o₀,v,p₀⟩
  let pack := o.sheets m params
  obtain ⟨_,b₀,_⟩ := y.limit
  have a₀ := Projection.total a u
  have l := (capped p a.toTotal).widen ((Strip.dimension α).le.trans t)
  have v₀ := inputR_time pack.rig.d e π s r₀ f w
  rw [Axis.length_eq,Fintype.card_fin] at v₀
  have a₁ : (inputR pack.rig.d e π s get f w).val =
      ((Projection.slots (project s e π)).hub, B.submatrix e e, f ∘ e, w ∘ e) := inputR_val _ e π s r₀ f w
  have b₁ := flow m pack.rig.T pack.worker _ (read π x)
    solve (complete d pack.rig o.bank α s x e ρ π mix)
    a₁ v₀ (show (read π x).val = π x from rfl) (show (read π x).time ≤ 3 from le_rfl)
    (solve_ok o₀ u a a₀ q (issue p e) l (π x))
    (fun _ r => complete_ok d b₀.bank v r a₀ z g)
  exact b₁.mono (charge y p₀ i j t)

end Local

end
end FastLDMI.TS2
