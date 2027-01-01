import FastLDMI.Arms.TJ.Queue.Prime

/-! # The activity scan on physical and synthetic rows -/

open Finset LDMI Sum
namespace FastLDMI.Arms.TJ.Queue.Installed
open Dag Lane
noncomputable section
variable {A I V K : Type} [Fintype A] [LinearOrder A] [Fintype I] [LinearOrder I]
    [Field K] [DecidableEq K]

/-- A row with a synthetic source block consists of a pointer to
the shared start addresses and a pointer to the physical row. A
column probe switches on its tag and fetches one scalar. -/
def examine (C : Board (Idx A I) K) (i : I) :
    List (Idx A I) → Measured Bool
  | [] => ⟨false,0⟩
  | j::js =>
    let v := examine C i js
    ⟨decide (C.2 (pos i) j ≠ 0) || v.result,
      v.time+steps [.read,.jump,.read,.read,.jump,.read,.jump,.jump,.write,.write]⟩

omit [LinearOrder A] [LinearOrder I] in
theorem examine_ok (C : Board (Idx A I) K) (i : I) (d : Axis (Idx A I)) :
    examine C i d.indices =
      ⟨decide (∃ j, C.2 (pos i) j ≠ 0),d.len*10⟩ := by
  have t (l : List (Idx A I)) : examine C i l =
      ⟨l.any (fun j => decide (C.2 (pos i) j ≠ 0)),l.length*10⟩ := by
    induction l with
    | nil => rfl
    | cons j js ih =>
      rw [examine,ih]
      simp only [List.any_cons,List.length_cons,Nat.add_mul,one_mul]
      rfl
  rw [t]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [d.contains]

def signal (C : Board (Idx A I) K) (d : Axis (Idx A I)) (i : Idx A I) :
    Measured Bool :=
  match ofLex i with
  | .inl _ => ⟨true,0⟩
  | .inr j => examine C j d.indices

theorem signal_ok (π : A → V) (J : V → Board I K) (H : I → I → K)
    (d : Axis (Idx A I)) (i : Idx A I) :
    (signal (feed π J H) d i).result = decide (i ∈ lights (feed π J H)) := by
  apply Bool.eq_iff_iff.mpr
  induction i using Lane.cases with
  | u a =>
    have v : (feed π J H).1 (src a) = 1 := rfl
    simp [lights,v,signal,src]
  | v i =>
    have v : (feed π J H).1 (pos i) = 0 := rfl
    change (examine (feed π J H) i d.indices).result = _ ↔ _
    rw [examine_ok]
    simp [lights,v]

theorem signal_time (C : Board (Idx A I) K) (d : Axis (Idx A I)) :
    (d.indices.map (fun i => (signal C d i).time)).sum = Fintype.card I*d.len*10 := by
  have e : d.indices.toFinset = univ := by ext i; simp [d.contains]
  rw [← List.sum_toFinset _ d.nodup,e,← toLex.sum_comp (g:=fun i => (signal C d i).time)]
  rw [Fintype.sum_sum_type]
  simp only [signal,examine_ok]
  simp [Nat.mul_assoc]

end
end FastLDMI.Arms.TJ.Queue.Installed
