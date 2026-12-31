import Rank2.Forest.Boolean

/-! Prefix selection from the labels of an earlier scan. The remaining
capacity is an integer register, updated on each successful test. The
returned list consists of the actual indices met on the selected branch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace CapList
variable {I K : Type} {A : Wire}

def spend : Code (Both A Index) (Both A Index) :=
  .pair .fst (.minus .snd (.number 1))

def walk (e : I → Bool) : List I → Flow (Both A Index) (fun _ : List I × Bool => A)
  | [] => .branch (.le .snd (.number 0)) (.send ([],true) .fst) (.send ([],false) .fst)
  | i::l =>
    .branch (.le .snd (.number 0)) (.send ([],true) .fst)
      (.branch (.flag (e i))
        (.after spend ((walk e l).bind fun a => .label (i::a.1,a.2)))
        (walk e l))

def scan (e : I → Bool) (l : List I) (k : ℕ) : Select A (List I × Bool) :=
  .keep (.number k) (walk e l)

variable [Field K] [DecidableEq K] {g : Gauge K} {x : A K} {w t : ℕ}

theorem decideBranch {J : Type} {V : J → Wire} {p : Code A Flag}
    {f f' : Flow A V} {c : Bool} {P : ∀ j, V j K → Prop}
    (hp : Meets (p.run (height g) x) c w 0)
    (hf : Arrives g (if c then f else f') x P t 0) :
    Arrives g (Flow.branch p f f') x P (w+1+t) 0 :=
  Flows.branch (b:=0) hp (Flows.change hf fun _ _ _ a => ⟨a.1,Nat.add_le_add_left a.2 _⟩)

theorem walked (g : Gauge K) (x : A K) (e : I → Bool) (l : List I) (k : ℕ) :
    Arrives g (walk e l) (x,k)
      (fun a y => a = ((l.filter e).take k,decide (k ≤ (l.filter e).length)) ∧ y = x)
      (8*l.length+3) 0 := by
  induction l generalizing k with
  | nil =>
    rw [walk]
    apply decideBranch (t:=0) (w:=2) (c:=decide (k ≤ 0)) ⟨rfl,le_rfl,le_rfl⟩
    split
    · next h => exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨by simpa using h.symm,rfl⟩
    next h => exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨by simpa using (Bool.eq_false_iff.mpr h).symm,rfl⟩
  | cons i l ih =>
    rw [walk]
    refine (decideBranch (t:=8*l.length+8) (w:=2) (c:=decide (k ≤ 0)) ⟨rfl,le_rfl,le_rfl⟩
      ?_).weaken (by rw [List.length_cons]; omega) le_rfl
    cases k with
    | zero =>
      rw [ite_eq_left (by decide : decide (0 ≤ 0) = true)]
      exact Arrives.send ⟨rfl,Nat.zero_le _,le_rfl⟩ ⟨by simp,rfl⟩
    | succ k =>
      rw [ite_eq_right (by simp : ¬ decide (k+1 ≤ 0) = true)]
      refine (decideBranch (t:=8*l.length+5) (w:=1) (c:=e i) ⟨rfl,le_rfl,le_rfl⟩
        ?_).weaken (by omega) le_rfl
      by_cases h : e i = true
      · rw [ite_eq_left h]
        refine (Arrives.after (w:=2) (h:=0) (b:=0) (v:=8*l.length+3) (y:=(x,k))
          ⟨rfl,le_rfl,le_rfl⟩ ?_).weaken (by omega) le_rfl
        refine Arrives.bind (v:=0) (b:=0) (ih k) ?_
        rintro _ _ ⟨rfl,rfl⟩
        exact Arrives.label ⟨by simp [h],rfl⟩
      rw [ite_eq_right h]
      exact ((ih (k+1)).change fun a y ha => by simpa [h] using ha).weaken (by omega) le_rfl

theorem scanned (g : Gauge K) (x : A K) (e : I → Bool) (l : List I) (k : ℕ) :
    Selects g (scan e l k) x
      (fun a => a = ((l.filter e).take k,decide (k ≤ (l.filter e).length)))
      (8*l.length+4) 0 :=
  (Arrives.keep (w:=1) (h:=0) ⟨rfl,le_rfl,le_rfl⟩ (walked g x e l k)).weaken
    (by omega) le_rfl

end CapList
end Rank2.Forest
