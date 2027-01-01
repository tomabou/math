import FastLDMI.Blocking.Pipe.Tier.LiteSlice

/-! # Page-local direct writes and the implicit zero convention -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
namespace Supplied
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I]

/-- `fun _ => 0` denotes the null sparse table. Writes occupy one
position in the range installed on this page. -/
def place (p : I → Result K) : List I → Result (I → K)
  | [] => ⟨fun _ => 0,0⟩
  | i::l =>
    let v := p i
    let r := place p l
    ⟨Function.update r.value i v.value,
      r.cost+(readNode 2+v.cost+store1+pass1)⟩

omit [Fintype I] [DecidableEq K] in
theorem place_eq (x : I → K) (t : ℕ) (l : List I) :
    place (fun i => ⟨x i,t⟩) l =
      ⟨fun i => if i ∈ l then x i else 0,l.length*(readNode 2+t+store1+pass1)⟩ := by
  induction l with
  | nil => simp [place]
  | cons i l ih =>
    simp only [place,ih,List.length_cons,Nat.succ_mul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]

theorem placed (o : Arms.Dag.Order I) (H : Finset I) (x : I → K) (t : ℕ) :
    place (fun i => ⟨x i,t⟩) (entries o H) =
      ⟨slice H x,H.card*(readNode 2+t+store1+pass1)⟩ := by
  rw [place_eq,entries_length]
  simp only [entries_mem,slice,Page.ofRow]

def combine (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) (k : I) :=
  let c := y k / x k
  let p := place (fun i => ⟨y i - c*x i,directRow+directRow+arith1+arith1⟩) (entries o H)
  Result.mk p.value (localOps 5 1 1+directRow+directRow+arith1+callWith 3+p.cost)

theorem combine_eq (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) (k : I) :
    combine o H x y k =
      ⟨slice H (localBlend H x y k).value,(localBlend H x y k).cost⟩ := by
  unfold combine
  simp only
  rw [placed]
  simp only [localBlend,Nat.add_assoc,two_mul]
  rfl

def wipe (o : Arms.Dag.Order I) (H : Finset I) (b : Mini I K) :=
  let p := place (fun i =>
    ⟨if i ∈ b.right.bits then 0 else b.x i,fetch1+fetch1+test1⟩) (entries o H)
  Result.mk p.value (localOps 5 1 1+callWith 2+p.cost)

theorem wipe_eq (o : Arms.Dag.Order I) (H : Finset I) (b : Mini I K) :
    wipe o H b = ⟨slice H (localClear H b).value,(localClear H b).cost⟩ := by
  rw [wipe,placed]
  simp only [localClear,Nat.add_assoc]
  rfl

theorem sliced_twice (H : Finset I) (u : I → K) : slice H (slice H u) = slice H u := by
  funext i
  by_cases n : i ∈ H
  · exact hit n _
  exact (miss n _).trans (miss n _).symm

theorem combined (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K)
    {k : I} (m : k ∈ H) :
    combine o H (slice H x) (slice H y) k =
      localBlend H (slice H x) (slice H y) k := by
  rw [combine_eq]
  generalize e : localBlend H (slice H x) (slice H y) k = z
  have c := localBlend_ok m x y
  rw [e] at c
  rw [c,sliced_twice,← c]

theorem wiped (o : Arms.Dag.Order I) (H : Finset I) (l : Lane I K) :
    wipe o H (Mini.store H (slice H) l) = localClear H (Mini.store H (slice H) l) := by
  rw [wipe_eq]
  generalize e : localClear H (Mini.store H (slice H) l) = z
  have c := localClear_ok H l
  rw [e] at c
  rw [c,sliced_twice,← c]

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
