import FastLDMI.TS2.Cross.Render

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Cross

open Compress Physical Sparse
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a n l : ℕ} {d : Fin n → Fin a}
    {z : State a K} {t : Fin l → Fin n} {π : Fin n → Fin l}
    {Z : Patch (Fin n) K l} {w : Fin n → ℕ} {i j h k : Fin n} {r u : Fin l}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {f : Clock.Row n K}
    {o : Local.Desk K} {E : ℕ} {mode : Bool}

variable {v : Sound z d t π Z s h k w B f}

variable {g : Fin n → Fin n} {D : Finset (Fin l)} {L : List (Fin l)}

variable {Q : Tables n l}

theorem render_ok (b : o.Valid mode a E) (v : Sound z d t π Z s h k w B f) :
    (render o z d t π s.hub Z k).Ensures (Write.Match z d t (desired z d t Z k) (age Z k))
      (700*E*(l+1)) := by
  obtain ⟨x,c⟩ := prepare_ok t π s.hub Z
  obtain ⟨r,u⟩ := panel_ok b v true
  obtain ⟨m,y⟩ := panel_ok b v false
  obtain ⟨g,p⟩ := priorities_ok Z k
  obtain ⟨i,j⟩ := v.width
  have q := Nat.mul_le_mul_right l (show n ≤ E from j.trans ((Nat.le_add_right a 2).trans b.space))
  have bound : 4+n*(16+l*36)+1+(300*E*(l+1)+1+(300*E*(l+1)+1+(4+n*13+1+1))) ≤
      700*E*(l+1) := by
    linarith only [i,j,q,b.space,Nat.zero_le n,Nat.zero_le (E*l)]
  unfold render
  apply Pulse.Ensures.mono _ bound
  apply Pulse.fixed x c
  apply Pulse.fixed r u
  apply Pulse.fixed m y
  apply Pulse.fixed g p
  exact ⟨⟨fun _ _ => rfl,fun _ _ => rfl,rfl,fun _ _ => v.rest⟩,le_rfl⟩

def execute (o : Local.Desk K) (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (π : Fin n → Fin l) (g : Fin n → Fin n) (Z : Patch (Fin n) K l) (k : Fin n) := do
  let F ← render o z d t π g Z k
  Write.execute z d t F

theorem execute_ok (b : o.Valid mode a E) (v : Sound z d t π Z s h k w B f) :
    (execute o z d t π s.hub Z k).Ensures (fun y =>
      Write.Filled z y.1 d (desired z d t Z k) (age Z k) ∧
      y.1.grade = z.grade + Clock.delta y.2 ∧ y.2.length = l+l) (1100*E*(l+1)) := by
  unfold execute
  apply Pulse.Ensures.then_le (render_ok b v) (m:=300*(a+1)*(l+1))
  · linarith only [Nat.mul_le_mul_right (l+1) b.space,b.space,Nat.zero_le a,Nat.zero_le (E*l)]
  exact fun _ q => Write.execute_ok v.index v.ready.inj q

end Cross

end
end FastLDMI.TS2
