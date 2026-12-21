import WLMI.Language.Meter
import WLMI.Fallback.Costs

/-! # Stack access and execution of a statically supplied pop loop -/
noncomputable section
namespace WLMI.Model
variable {K X Y Z U : Type} [Field K] [DecidableEq K] {a b c : ℕ}

def pop : List U → Option (U × List U)
  | [] => none
  | u :: us => some (u,us)

namespace Build

def push {f : X → U} {g : X → List U} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x :: g x) (a+b+1+2) :=
  (p.pair q).seq (atom .push)

def uncons {f : X → List U} (p : Build K f a) :
    Build K (fun x => pop (f x)) (a+2) := p.seq (atom .pop)

def headCode {f : X → List U} (p : Build K f a) :
    Build K (fun x => (f x).head?) (a+2+2+max 2 6) := by
  apply (casesO (p := fun x => pop (f x)) (f := fun _ => none)
      (g := fun _ t => Option.some t.1) p.uncons (atom .nil)
      (Build.some (proj₁ (atom .snd)))).equal
  intro x; cases f x <;> rfl

/-- Code for a loop bound or an index derived from the dimensions. -/
def natural (n : ℕ) : Build K (fun _ : X => n) 4 :=
  (atom (.index (⟨n,Nat.lt_succ_self _⟩ : Fin (n+1)))).seq (atom .val)

def natLE {f g : X → ℕ} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => decide (f x ≤ g x)) (a+b+1+2) :=
  (p.pair q).seq (atom .nle)

def realEq {f g : X → ℝ} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => decide (f x = g x)) (a+b+3+1+max (b+a+3) 2) := by
  apply (branch (rle p q) (rle q p) (atom .no)).equal
  intro x
  by_cases h : f x ≤ g x
  · by_cases h' : g x ≤ f x
    · simp [le_antisymm h h']
    · simp [h,h',ne_of_lt (lt_of_not_ge h')]
  · simp [h,ne_of_gt (lt_of_not_ge h)]

end Build

namespace Meter

theorem unwind_spec {d : U → List U → Y → Y × ℕ} {h : U → List U → Y → Y}
    (hs : ∀ u us y, (d u us y).1 = h u us y ∧ (d u us y).2 ≤ a)
    {f : List U → Y → Y}
    (h₀ : ∀ y, f [] y = y)
    (h₁ : ∀ u us y, f (u::us) y = f us (h u us y)) (l : List U) (y : Y) :
    (unwindRun d l y).1 = f l y ∧ (unwindRun d l y).2 ≤ l.length*(a+3)+1 := by
  induction l generalizing y with
  | nil => simp [unwindRun,h₀]
  | cons u us ih =>
    simp only [unwindRun,addCost,(hs u us y).1,h₁,List.length_cons,Nat.succ_mul]
    exact ⟨(ih _).1,by have := (hs u us y).2; have := (ih (h u us y)).2; omega⟩

def unwind {f : List U → Y → Y} {h : U → List U → Y → Y}
    (h₀ : ∀ y, f [] y = y) (h₁ : ∀ u us y, f (u::us) y = f us (h u us y))
    (p : Build K (fun z : U × List U × Y => h z.1 z.2.1 z.2.2) a) :
    Meter K (fun z : List U × Y => f z.1 z.2) (fun z => 6+z.1.length*(2+a+3)) := by
  let step := (Build.atom (.snd (X := List U × Y))).seq p
  refine ⟨.unwind (.atom .fst) (.atom .snd) step.program,fun x => ?_⟩
  have hx := unwind_spec (d := fun u us y => step.program.run (x,u,us,y)) (h := h)
    (a := 2+a) (fun u us y => step.spec (x,u,us,y)) h₀ h₁ x.1 x.2
  simp only [Cmd.run,addCost,Atom.ticks]
  exact ⟨hx.1,by have := hx.2; omega⟩
end Meter
end WLMI.Model
