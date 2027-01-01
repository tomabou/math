import FastLDMI.TS2.Probe.Raw

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Probe

open Physical Compress
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m E : ℕ} {d : Fin a → V} {e : Fin n → V}
    {X : Info V K} {p : Place a n m} {z : State a K}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {Y : Matrix (Fin n) (Fin m) K}
    {u : Fin m → Clock.Row a K} {r : Clock.Row a K}
    {o : Local.Desk K}

def many (p : Place a n m) (d : Fin a → V) (x : Bed V K) :=
  roll (List.finRange m) (query p d x) [] Pulse.cons

theorem many_ok (p : Place a n m) (d : Fin a → V) (x : Bed V K) :
    (many p d x).Ensures (· = List.ofFn (calls p d x)) (3+m*(15+a*44)) := by
  constructor
  · have u (j : Fin m) : (query p d x j).val = calls p d x j := (query_ok ..).1
    simp only [many,roll_val,List.ofFn_eq_map,u,Pulse.cons]
    rw [List.foldr_cons_eq_append,List.append_nil]
  refine (roll_le _ _ _ (n:=4+a*44) (m:=5) (fun j => (query_ok p d x j).2)
    (fun _ _ => le_rfl)).trans ?_
  rw [List.length_finRange]
  linarith

def packet (p : Place a n m) (d : Fin a → V) (x : Bed V K) (h : V) (φ : V → K) := do
  let v ← start d x h φ
  let Q ← many p d x
  Pulse.cons v Q

theorem packet_ok (p : Place a n m) (d : Fin a → V) (x : Bed V K) (h : V) (φ : V → K) :
    (packet p d x h φ).Ensures (· = raw p d x h φ) (50*(a+1)*(m+1)) := by
  obtain ⟨t,g⟩ := start_ok d x h φ
  obtain ⟨u,w⟩ := many_ok p d x
  simp only [packet,Pulse.Ensures,raw,bind_val,bind_time,t,u,Pulse.cons]
  exact ⟨trivial,by linarith [Nat.zero_le (a*m)]⟩

def image (p : Place a n m) (d : Fin a → V) (x : Bed V K) (z : State a K) :=
  fun i => z.grade *ᵥ calls p d x i

theorem response (p : Place a n m) (d : Fin a → V) (x : Bed V K)
    (h : V) (φ : V → K) (z : State a K) :
    Clock.replies z.grade (raw p d x h φ) =
      (z.grade *ᵥ source d x h φ) :: List.ofFn (image p d x z) := by
  rw [Clock.replies,raw,List.map_cons,List.map_ofFn]
  rfl

end Probe

end
end FastLDMI.TS2
