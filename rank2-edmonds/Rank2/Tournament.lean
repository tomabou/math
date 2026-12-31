import Rank2.GridCode
/-! Comparing two scalar scores, not comparing their masks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Grid
open Code Run
variable {m : ℕ} {K : Type} [Field K] [DecidableEq K] {W : Wire}
    {b w : ℕ} {g : Gauge K}

def pick (x y : Score m) : Score m :=
  if x.1 ≤ y.1 then
    if y.1 ≤ x.1 then
      if x.2.1 ≤ y.2.1 then x else y
    else y
  else x

theorem pick_property (x y : Score m) :
    (pick x y = x ∨ pick x y = y) ∧ Wins (pick x y) x ∧ Wins (pick x y) y := by
  unfold Wins pick
  split_ifs <;> simp only <;> grind

def decideScore : Code (Both (Scores m) (Scores m)) (Scores m) :=
  .cond (.le (.seq .fst .fst) (.seq .snd .fst))
    (.cond (.le (.seq .snd .fst) (.seq .fst .fst))
      (.cond (.le (.seq .fst (.seq .snd .fst)) (.seq .snd (.seq .snd .fst))) .fst .snd)
      .snd)
    .fst

theorem decideScore_meets (h : K → ℕ) (x y : Score m) :
    Meets (decideScore.run h (x,y)) (pick x y) 6 0 := by
  by_cases h₁ : x.1 ≤ y.1 <;> by_cases h₂ : y.1 ≤ x.1 <;>
    by_cases h₃ : x.2.1 ≤ y.2.1 <;>
    simp [decideScore,run,Meets,Run.pure,Run.bind,Run.step,pick,h₁,h₂,h₃]

def tournament (f : Word m → Code W (Scores m)) :
    List (Word m) → Code W (Scores m)
  | [] => f (fun _ => 0)
  | c::l => call decideScore (f c) (tournament f l)

theorem tournament_meets {f : Word m → Code W (Scores m)} {x : W K} {B : Basic m K}
    (hf : ∀ c, Meets ((f c).run (height g) x) (score B c) w b)
    (l : List (Word m)) :
    ∃ c, Meets ((tournament f l).run (height g) x) (score B c) ((l.length+1)*(w+6)) b ∧
      ∀ d ∈ l, Wins (score B c) (score B d) := by
  induction l with
  | nil =>
    refine ⟨_,(hf (fun _ => 0)).weaken (by simp) le_rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨c,hc,hbest⟩ := ih
    obtain ⟨he,h1,h2⟩ := pick_property (score B a) (score B c)
    have hh := call_meets (hf a) hc (decideScore_meets (height g) _ _)
    have h' := hh.weaken (w' := ((a::l).length+1)*(w+6))
      (by rw [List.length_cons,Nat.succ_mul (l.length+1)]; omega)
      (show max (max b b) 0 ≤ b by simp)
    have hb (d : Word m) (hd : d ∈ a::l) :
        Wins (pick (score B a) (score B c)) (score B d) := by
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact h1
      · exact h2.trans (hbest d hd')
    rcases he with h | h
    · rw [h] at h' hb
      exact ⟨a,h',hb⟩
    · rw [h] at h' hb
      exact ⟨c,h',hb⟩

def search (p : Elim.Solve (Box m) (Box m)) : Code (Buf m) (Scores m) :=
  tournament (evaluate p) Finset.univ.toList

def searchW (n m w : ℕ) := (3^m+1)*(oneW n m w+6)

theorem search_meets {n H : ℕ} {B : Basic m K} {p : Elim.Solve (Box m) (Box m)}
    (hp : Elim.Gauss p w (4*n) H)
    (hB : B.Small g b) (hn : 0 < n) (hm : m*4 ≤ n) :
    ∃ c : Word m, Meets ((search p).run (height g) B.buf) (score B c) (searchW n m w)
      (solveH n H (b+7)) ∧ ∀ d : Word m, Wins (score B c) (score B d) := by
  obtain ⟨c,hc,hd⟩ := tournament_meets
    (fun d => evaluate_meets hp d hB hn hm) Finset.univ.toList
  refine ⟨c,?_,fun d => hd d (by simp)⟩
  simpa [search,searchW,Word,Tag,Fintype.card_fun] using hc

end Rank2.Grid
