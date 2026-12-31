import Rank2.Forest.Offsets
import Rank2.Forest.Pick

/-!
# Charged evaluation and selection of a requested move
The short list includes both the numerical choice on a fixed alphabet
and the specific nonzero test to retain under later moves.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Micro
open Internal Bundle Circuit Transfer Pencil Run Code Palette

structure Request (m : ℕ) (J T : Type) where
  i : Fin m
  j : Fin m
  choice : Choice
  rule : Circuit.Sum (Key m J T)

variable {A B : Wire} {m d w h H v n : ℕ} {K J T : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {Z : Code A (Point d)} {z : Fin d → K} {hd : 15 ≤ d}
    {P : Palette m J T K} {q : Reader A (Key m J T)}
    {l : List (Request m J T)} {u : Request m J T} {Q : B K → Prop}

def Request.Success (hd : 15 ≤ d) (z : Fin d → K) (P : Palette m J T K) (u : Request m J T) :=
  ∃ S, Resolves P.C (scales (offset hd z u.i u.j u.choice)) S ∧
    u.rule.value (P.moved S).read ≠ 0

def attempt (hd : 15 ≤ d) (Z : Code A (Point d)) (q : Reader A (Key m J T))
    (u : Request m J T) :=
  checks q (axes u.i u.j) (trial hd Z u.i u.j u.choice)
    (u.rule.eval (read q (axes u.i u.j)))

def attemptW (w n : ℕ) := trialW w + (n*(readW w+3)+1+5)
def attemptH (h n : ℕ) := max (trialH h) (n*(readH h (trialH h)+7)+2)

open scoped Classical in
theorem attempt_ok (hd : 15 ≤ d) (hq : Supplies g q x P.read w h)
    (hZ : Cost g Z x z 0 h) (hw : 2 ≤ w) (hh : 2 ≤ h) (hn : u.rule.weight ≤ n) :
    Meets ((attempt hd Z q u).run (height g) x) (decide (Request.Success hd z P u))
      (attemptW w n) (attemptH h n) := by
  let σ := axes u.i u.j
  obtain ⟨f,hf,he⟩ := checks_ok hq (trial_ok hd hZ hw hh u.i u.j u.choice)
    (z := fun S => u.rule.value (P.moved (Palette.insert σ S)).read)
    (e := u.rule.eval (read q σ))
    (fun f S hs => Circuit.Sum.eval_bound (read_ok hq hs σ f) hn) σ
  have heq : f = true ↔ Request.Success hd z P u :=
    he.trans (small_iff (fun S => u.rule.value (P.moved S).read ≠ 0))
  rwa [← Bool.eq_iff_iff.mpr (heq.trans decide_eq_true_iff.symm)]

abbrev Tail (A B : Wire) (m : ℕ) (J T : Type) := Request m J T → Code A B

def select (hd : 15 ≤ d) (Z : Code A (Point d)) (q : Reader A (Key m J T))
    (l : List (Request m J T)) (k : Tail A B m J T) (fallback : Code A B) :=
  Branch.pick (attempt hd Z q) l k fallback

theorem select_runs {k : Tail A B m J T} (hd : 15 ≤ d) (fallback : Code A B)
    (hq : Supplies g q x P.read w h) (hZ : Cost g Z x z 0 h) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (hn : ∀ u ∈ l, u.rule.weight ≤ n) (hy : ∃ u ∈ l, Request.Success hd z P u)
    (hk : ∀ u ∈ l, Request.Success hd z P u → Runs g (k u) x Q v H) :
    Runs g (select hd Z q l k fallback) x Q
      (l.length*(attemptW w n+1)+v) (max (attemptH h n) H) := by
  classical
  exact Branch.pick_prop (Request.Success hd z P) fallback
    (fun i hi => attempt_ok hd hq hZ hw hh (hn i hi)) hy hk

end Rank2.Forest.Micro
