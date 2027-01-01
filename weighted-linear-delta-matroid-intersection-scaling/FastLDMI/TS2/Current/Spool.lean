import FastLDMI.TS2.Current.Archive

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Current

open Pulse (ref read fmul fsub tab tab_val tab_le bind_val bind_time ref_val ref_time
  test test_val test_time equal)
open Unroll
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {v : Axis V} {P : Input V K} {r f : V → K} {k : ℕ}
    {x y : Stripe V K} {D : Finset V} {s : Fin k → Event V K}
    {o : Event V K} {L M : Matrix V V K} {h : V}

open Recursive
variable {m : ℕ} {Q G B : PairTable m K} {p : Labels m} {α : Labels m → K}
    {u : Axis (Space m)} {S : Chart (Nodes m) (Fin m) K}
    {W : Finset (Space m)} {t : Fin k → Event (Space m) K}

variable [DecidableEq K]
def spool (u : Axis (Space m)) (Q : PairTable m K) (α : Labels m → K)
    (y : Store (Space m) K) := do
  let t ← unroll u y
  let b ← Pulse.fst t
  let r ← Pulse.snd t
  let s ← Pulse.vector r
  value u Q α b s

private theorem bound {n b : ℕ} (l : b ≤ n) :
    172*(n+1)^2+1+(2+1+(2+1+(4+b*7+1+900*(n+1)^2))) ≤ 1100*(n+1)^2 := by
  nlinarith only [l,Nat.zero_le n,Nat.zero_le (n^2)]

theorem spool_ok {y : Store (Space m) K} {H : Matrix (Space m) (Space m) K}
    (u : Axis (Space m)) (a : Alt S.mat)
    (F : Arbor.Forest (plant S) All y H) (q : Localized Q) (α : Labels m → K) :
    (spool u Q α y).Ensures (Result S Q α H) (1100*(u.len+1)^2) := by
  obtain ⟨⟨Z,c⟩,l,t⟩ := Unroll.verified u (Harvest.Code.nilPivot (P:=plant S) a y.q) F
  obtain ⟨w,x,_,_,z⟩ := c.path
  have h := value_val u w a q α
  rw [x,z] at h
  have e : m ≤ u.len := by
    rw [u.length_eq]
    simp only [Recursive.Space,Global.Point,Axes,Fintype.card_sum,Fintype.card_fin]
    omega
  unfold spool
  apply Pulse.after_le t (bound (l.trans_eq u.length_eq.symm))
  apply Pulse.after_time (n:=2) le_rfl
  apply Pulse.after_time (n:=2) le_rfl
  apply Pulse.fixed (Pulse.vector_val _) (Pulse.vector_time _).le
  exact ⟨h,value_time _ _ _ _ _ e (l.trans_eq u.length_eq.symm)⟩

end Current

end
end FastLDMI.TS2
