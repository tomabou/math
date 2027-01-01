import FastLDMI.TS2.Clock.Wave

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Clock

open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a b c n m l d r D C : ℕ} {δ : MM.Bank}

variable {E : ℕ} {Q : Msg a K} {U : Edits a K} {G : Surface a K}

def mergeRow (f g : Row a K) :=
  tab (Strip.fin a) fun i => do
    let x ← read f i
    let y ← read g i
    Pulse.fadd x y

theorem mergeRow_time (f g : Row a K) : (mergeRow f g).time ≤ 4+a*15 := by
  refine (tab_le _ (n:=11) (fun _ => le_rfl)).trans ?_
  rw [Strip.fin_len]

def merge : Msg a K → Msg a K → Pulse (Msg a K)
  | [],_ => do let _ ← ref false; ref []
  | _::_,[] => do let _ ← ref false; let _ ← ref false; ref []
  | x::p,y::q => do
    let v ← ref x
    let w ← ref y
    let u ← mergeRow v w
    let _ ← ref p
    let _ ← ref q
    let t ← merge p q
    Pulse.cons u t

theorem merge_ok (G H : Surface a K) (Q : Msg a K) :
    (merge (replies G Q) (replies H Q)).Ensures
      (· = replies (G+H) Q) (4+Q.length*(25+a*15)) := by
  induction Q with
  | nil => exact ⟨rfl,by simp [merge,replies]⟩
  | cons x Q ih =>
    obtain ⟨e,t⟩ := ih
    have c := mergeRow_time (G *ᵥ x) (H *ᵥ x)
    change (merge (G *ᵥ x :: replies G Q) (H *ᵥ x :: replies H Q)).Ensures
      (· = (G+H) *ᵥ x :: replies (G+H) Q) _
    rw [merge]
    simp only [Pulse.Ensures,bind_time,bind_val,ref_time,ref_val,List.length_cons,add_mulVec,
      Pulse.cons,e]
    exact ⟨rfl,by linarith only [t,c]⟩

def advance (δ : MM.Bank) (U : Edits a K) (Q Y : Msg a K) := do
  let b ← Pulse.head Q
  Pulse.cases b (fun _ => ref []) fun _ => do
    let L ← wave δ U Q
    merge Y L

end Clock

end
end FastLDMI.TS2
