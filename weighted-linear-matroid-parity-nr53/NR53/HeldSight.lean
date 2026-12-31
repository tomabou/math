import NR53.HeldCommand

/-! The direct response uses the fully expanded signed table, including internal coefficients. It depends neither on scheduling nor on the representation chosen for the directions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}
variable {δ : ℝ} {b o : Bool} {l : ℕ} {z : Frame F}
variable {q : Command F} {y : Frame F}

def observe (A : Grid F) (q : Command F) : Answers F :=
  let d := q.2.2.2.1.1
  let u := q.2.2.2.1.2.1
  let p := q.2.2.2.1.2.2
  let i := first q
  let j := second q
  let a := q.2.2.2.2.1
  let b := q.2.2.2.2.2
  (A i j,previous A d d i j,challenge p p A d a j,probe (gate A u u p p) a b,probe A a b)

def answerAt (n : ℕ) (B : Grid F) (q : Command F) :=
  if decide (tag q < 4) then idle else observe (signed n B) q

theorem Picture.alternate (v : Picture z B) (a : i < z.1.2) (e : j < z.1.2) :
    now z i j = signed z.1.1 B i j := by
  change signed z.1.1 (Held.view z) i j = _
  by_cases h : i < z.1.1
  · simp [signed,h,v i h j e]
  · by_cases k : j < z.1.1
    · simp [signed,h,k,v j k i a]
    · simp [signed,h,k]

theorem Query.congr (e : Query p q) (u : ∀ i < p, ∀ j < p, A i j = B i j) :
    observe A q = observe B q := by
  dsimp only [observe,previous,express,challenge]
  have t (i) (a : i < p) (j) (b : j < p) :
      gate A q.2.2.2.1.2.1 q.2.2.2.1.2.1 q.2.2.2.1.2.2 q.2.2.2.1.2.2 i j =
        gate B q.2.2.2.1.2.1 q.2.2.2.1.2.1 q.2.2.2.1.2.2 q.2.2.2.1.2.2 i j := by
    rw [gate,gate,u i a j b]
  rw [u _ e.row _ e.col,probe_congr (e.source.reverse _ e.row) (e.source.reverse _ e.col) u,
    probe_congr e.left (e.source.reverse _ e.col) u,probe_congr e.left e.right u,
    probe_congr e.left e.right t]

theorem Picture.respond (u : Picture z B) (a : Admits z q) :
    response z q = answerAt z.1.1 B q := by
  unfold response answerAt
  split
  · rfl
  · rename_i h
    exact (a.query (Nat.le_of_not_gt (fun e => h (decide_eq_true e)))).congr
      (fun _ l _ r => u.alternate l r)

theorem Picture.update (u : Picture z B) (v : Stored z w) (a : Admits z q) :
    Picture (Online.update z q) (explicit B q) := by
  by_cases g : tag q = 0
  · simp [Online.update,explicit,g]
    exact fun _ l _ r => ((a.send g).rectangular v l r).trans (u _ l _ r)
  by_cases h : tag q = 1
  · simp [Online.update,explicit,h]
    exact fun _ l _ r => ((a.pair h).matches.view_eq v l r).trans (u _ l _ r)
  by_cases i : tag q = 2
  · simp [Online.update,explicit,i]
    exact u.rotate (a.one (by omega) (by omega)) (a.two (by omega) (by omega))
      (a.diff i) (a.left i) (a.right i) _
  by_cases j : tag q = 3
  · simp [Online.update,explicit,j]
    exact u.shear (a.one (by omega) (by omega)) (a.two (by omega) (by omega))
      (a.centered j) (a.source j) _
  simpa [Online.update,explicit,g,h,i,j] using u

end NR53.Held.Online
