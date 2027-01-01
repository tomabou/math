import GeneralMatching.Driver.Spec
import GeneralMatching.Walk.AncestorsCode
import GeneralMatching.Output.Theorem

/-! 外側同士の辺。二本の道が同じ節点で終われば縮約して続行し、
異なる始点で終われば増加したマッチングを返す。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section

def resolve (E : Context) (X : State) (j e : ℕ) (a : Search.Result) : Driver.Next :=
  if decide (a.1.1 = a.2.1) then .inl (commit E X (close E.1.1 X j e a))
  else .inr (Output.emit (E,X,e,a))

def meet (E : Context) (X : State) (i j e : ℕ) : Driver.Next :=
  resolve E X j e (ancestors E X i j)

namespace P
open WM.Machine WM.Machine.Code

def resolve : Code ℝ (fun x : Request × Search.Result =>
    Walk.resolve x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2) :=
  let E := arg.fst.fst.fst
  let X := arg.fst.fst.snd
  let a := arg.snd
  let D := ((E.fst.fst.pair X).pair (arg.fst.snd.pair a)).seq close
  let Y := (E.pair (X.pair D)).seq commit
  let out := (E.pair (X.pair (arg.fst.snd.snd.pair a))).seq Output.P.emit
  branch (a.fst.fst.binary a.snd.fst .eqI) Y.inl out.inr

def meet : Code ℝ (fun x : (Input × ℕ × ℕ) × ℕ =>
    Walk.meet x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2) :=
  let data := arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd)
  (data.pair (arg.fst.seq ancestors)).seq resolve

theorem resolve_time (E : Context) (X : State) (j e : ℕ) (a : Search.Result) :
    resolve.time (((E,X),j,e),a) ≤
      (if a.1.1 = a.2.1 then
        close.time ((E.1.1,X),(j,e),a) + commit.time (E,X,Walk.close E.1.1 X j e a)
      else Output.P.emit.time (E,X,e,a)) + 150 := by
  unfold resolve
  rw [time_branch]
  simp only [decide_eq_true_eq]
  split <;> scalar_time <;> omega

theorem meet_time (E : Context) (X : State) (i j e : ℕ) :
    meet.time (((E,X),i,j),e) ≤ ancestors.time ((E,X),i,j) +
      resolve.time (((E,X),j,e),Walk.ancestors E X i j) + 40 := by
  unfold meet; scalar_time; omega

end P

theorem meet_spec {E : Context} {X : State} {M : World} {G : Network} {d i j e : ℕ}
    (u : Resources E G) (h : Good E G d X M) (a : Search.Arc (Search.board M.F G M.y) i e j)
    (l : Search.Outer M.s i) (r : Search.Outer M.s j) :
    ∃ c, Driver.StepOk E G d X M (meet E X i j e) c ∧ 1 ≤ c ∧
      P.meet.time (((E,X),i,j),e) ≤ 12000000*square E.1.1*c := by
  obtain ⟨hit,search⟩ := P.ancestors_spec u h
    (mem_light.mpr ⟨a.left,l⟩) (mem_light.mpr ⟨a.right,r⟩)
  have total := P.meet_time E X i j e
  rw [meet]
  generalize ancestors E X i j = z at hit search total ⊢
  have run := P.resolve_time E X j e z
  simp only [resolve,decide_eq_true_eq]
  by_cases eq : z.1.1 = z.2.1
  · rw [if_pos eq] at run ⊢
    obtain ⟨N,S,p,cost⟩ := h.close u a hit eq
    have work := P.commit_time p u
    have form := P.close_time E.1.1 X j e z
    have bound := Nat.mul_le_mul_left (square E.1.1) cost
    have pos : 1 ≤ square E.1.1*(Search.len z+1) := Nat.mul_pos (square_pos E.1.1) (Nat.succ_pos _)
    refine ⟨_,⟨N,p.ok h u⟩,le_trans (Nat.succ_pos _) cost,?_⟩
    simp only [Nat.mul_assoc] at search work form ⊢
    omega
  · rw [if_neg eq] at run ⊢
    obtain ⟨le,valid,done⟩ := Output.emit_spec u h a hit eq
    have bound := Nat.mul_le_mul_left (square E.1.1) (h.length hit)
    rw [Nat.mul_left_comm] at bound
    have pos : 1 ≤ 2^E.1.1 := Nat.pow_pos (by decide)
    have := Nat.mul_pos (square_pos E.1.1) pos
    refine ⟨_,⟨le,valid,le_rfl⟩,pos,?_⟩
    simp only [Nat.mul_assoc] at search done ⊢
    omega

end
end GM.Walk
