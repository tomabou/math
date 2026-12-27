import WLMI.ThreadBits.SeatHeight

/-! # Pure price shifts, marks, and the complementary index order -/
noncomputable section
namespace WLMI.ThreadBits.Seats
open WLMI.History WLMI.Model WLMI.Gauss WLMI.Copanel WLMI.Skin WLMI.Height WLMI.Layer
open WLMI.Twin (tree Value draw)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r t u v b j a l p s d : ℕ} {A : Skin.Pack K n r} {x : Copanel.Task K n r}
    {z : Copanel.Seat K n r} {Q : Copanel.Select K n r u} {T : Skin.Kit K n r t}
    {B : MM.Product K n n r v} {F : MM.Family s s s (s+s+d)}
set_option maxRecDepth 4096
set_option maxHeartbeats 240000

theorem peak (n : ℕ) : plain (tree (Build.peakCode (K:=K) (n:=n)).program) := by
  apply Wide.loop rfl
  rw [Start.uncast]
  · rfl
  · funext z; simp only [max_def]

theorem shift (n : ℕ) : plain (tree (Copanel.shiftCode (K:=K) (n:=n)).program) :=
  cat (fork rfl (cat rfl (peak _))) rfl

theorem red (n : ℕ) : plain (tree (Copanel.redWtCode (K:=K) (n:=n)).program) :=
  cat (fork rfl (shift _)) rfl

theorem blue (n : ℕ) : plain (tree (Copanel.blueWtCode (K:=K) (n:=n)).program) :=
  cat (fork rfl (shift _)) rfl

theorem mark (n r : ℕ) : plain (tree (Copanel.markCode (K:=K) (n:=n) (r:=r)).program) :=
  cat (fork (cat rfl (blue _)) rfl) rfl

theorem scores (n r : ℕ) : plain (tree (Copanel.scoresCode (K:=K) (n:=n) (r:=r)).program) :=
  cat (fork rfl (fork (cat rfl (mark _ _)) (cat rfl (shift _)))) rfl

theorem rest (h : 0 < n+r) : plain (tree (Copanel.restCode (K:=K) (n:=n) (r:=r) h).program) :=
  cat (cat rfl (Orders.sort rfl h)) rfl

end WLMI.ThreadBits.Seats
end
