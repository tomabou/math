import GeneralMatching.Finish.State

/-! 未被覆数を二ずつ減らす。停止のために初期の未被覆数をループ上限に使う。 -/
namespace GM.Finish
open WM WM.Machine WM.Machine.Code Finset Search
noncomputable section
variable {G : Network} {F : Tree} {K : Cycles} {y : ℕ → ℝ}
  {J : Graph} {n a k d m Q : ℕ} {w : GM.Edges} {b : Files} {u : Stage} {x : Situation}

namespace Augmenter
variable (a' : Augmenter)

abbrev Carry := ℕ × Situation
abbrev Job := Supply × Carry

def step (v : Job × Carry) : Carry :=
  if decide (v.2.1 = 0) then v.2 else (v.2.1-2,a'.run (v.1.1,v.2.2))
def repeatStep (v : Job) := (fun c => a'.step (v,c))^[v.2.1] v.2

def once : Code ℝ a'.step :=
  branch (arg.snd.fst.binary (atom .zeroI) .eqI) arg.snd
    ((arg.snd.fst.binary (nat 2) .minusI).pair ((arg.fst.fst.pair arg.snd.snd).seq a'.code))

def runAll : Code ℝ a'.repeatStep :=
  times arg.snd.fst arg.snd a'.once

def Status (n : ℕ) (G : Network) (d i : ℕ) (v : Carry) :=
  Valid n G v.2 v.1 ∧ v.1 ≤ d-i

theorem step_spec (g : Domain n m w b G) {i : ℕ} {c : Carry} (h : Status n G d i c) :
    Status n G d (i+1) (a'.step (((n,m,w,b),d,x),c)) ∧
    a'.once.time (((n,m,w,b),d,x),c) ≤ a'.fee n + 55 := by
  obtain ⟨hc,le⟩ := h
  by_cases e : c.1 = 0
  · constructor
    · simpa only [step,decide_eq_true e,ite_true] using
        (show Status n G d (i+1) c from ⟨hc,by omega⟩)
    unfold once; scalar_time; simp [e]
  obtain ⟨_,r,t⟩ := a'.spec g hc (by omega)
  constructor
  · simp only [step,decide_eq_true_eq,if_neg e,Status]
    exact ⟨r,by omega⟩
  unfold once; scalar_time
  simp [e,nat_time]
  omega

theorem runAll_spec (g : Domain n m w b G) (h : Valid n G x d) :
    Valid n G (a'.repeatStep ((n,m,w,b),d,x)).2 0 ∧
    a'.runAll.time ((n,m,w,b),d,x) ≤ (a'.fee n+62)*d+20 := by
  have f := times_spec (W:=ℝ) arg.snd.fst arg.snd a'.once ((n,m,w,b),d,x) (Status n G d)
    (a'.fee n+55) ⟨h,le_rfl⟩ (fun _ _ _ => a'.step_spec g)
  change Status n G d d (a'.repeatStep ((n,m,w,b),d,x)) ∧ _ at f
  obtain ⟨⟨fin,hle⟩,time⟩ := f
  rw [Nat.sub_self,Nat.le_zero] at hle
  rw [hle] at fin
  refine ⟨fin,?_⟩
  unfold runAll; apply time.trans
  rw [show 7+(a'.fee n+55)=a'.fee n+62 by omega]; scalar_time; omega

end Augmenter
end
end GM.Finish
