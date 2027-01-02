import NR15.Run.Adapt

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Quick
variable {u : X → Bool} {n m : X → ℕ} {f g : X → Y}

theorem choice (t : Fixed F u) (a : Quick F n f) (b : Quick F m g) :
    Quick F (fun x => if u x then n x else m x)
      (fun x => if u x then f x else g x) := by
  have e := unit (fun x => if u x then n x else m x)
  apply Paid.split e (t.paid _ e)
  · refine (a.app (e.pull Subtype.val) ?_).congr ?_
    · intro i; simp [i.property]
    intro i; simp [i.property]
  refine (b.app (e.pull Subtype.val) ?_).congr ?_
  · intro i; simp [i.property]
  intro i; simp [i.property]

theorem select (t : Fixed F u) (a : Quick F n f) (b : Quick F m g)
    {h : X → Y} (ag : ∀ x, u x = true → h x = f x) (bg : ∀ x, u x ≠ true → h x = g x) :
    Quick F (fun x => if u x then n x else m x) h := by
  apply Paid.congr (choice t a b)
  intro x;split
  next e => exact (ag _ e).symm
  next e => exact (bg _ e).symm

theorem compose {d : Y → ℕ} {g : Y → Z} (k : Quick F d g) (a : Fixed F f) :
    Quick F (fun x => d (f x)) (fun x => g (f x)) :=
  (fixed _ a).seq k (fun _ => rfl)

theorem use {d : Y → ℕ} {g : Y → Z} (k : Quick F d g) (a : Fixed F f)
    {W : Type} {w : X × Z → W} (p : Fixed F w) :
    Quick F (fun x => d (f x)) (fun x => w (x,g (f x))) :=
  ((fixed _ Fixed.var).pair (k.compose a)).thenFixed p

end Quick

namespace Flow
def echo (S X : Type) (idle : X) : Print S X X := fun a b t =>
    tab idle a.1.1 a.2 = b ∧ 1 ≤ t ∧ (a.1.1:ℝ) ≤ t

theorem bill_echo (S X : Type) (idle : X) (i : Fixed F (fun _ : S => idle)) :
    Bill F (echo S X idle) := by
  apply Bill.uniform
  intro I a b T w
  let p := Fixed.var (F:=F) (X:=(ℕ × S) × Mem X)
  let y := Fixed.var (F:=F) (X:=((ℕ × S) × Mem X) × ℕ)
  exact (p.fst.fst.payTab (p.fst.snd.seq i) (y.fst.snd.get y.snd) a
    (fun j => (w j).2.1) (fun j => (w j).2.2)).congr fun j => (w j).1

theorem display {S X : Type} {B : ℕ} {l : List X}
    (idle : X) (s : S) (o : 1 ≤ t) (u : (B:ℝ) ≤ t) (w : l.length = B) :
    ∃ out, Shows out (l.map id) ∧ ∀ d, Shows d l → echo S X idle ((B,s),d) out t := by
  subst B
  rw [List.map_id]
  refine ⟨fun j => l[j]?.getD idle,fun j v => by simp [v],fun d m => ⟨?_,o,u⟩⟩
  funext i
  by_cases e : i < l.length
  · simp [m _ e,e]
  rw [tab_out _ _ (le_of_not_gt e),List.getElem?_eq_none (le_of_not_gt e)];rfl

end Flow

end NR15.Run
