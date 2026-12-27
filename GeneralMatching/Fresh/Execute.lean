import GeneralMatching.Fresh.Bound

/-! 二つの目的に共通の帰着。乱数列を固定すれば、作業領域の初期値を変えても
答えも時間も変わらない。乱数の参照元は更新しない。 -/
namespace GM.Fresh
open WM WM.Machine WM.Machine.Code
noncomputable section
open scoped BigOperators
variable {G J : Graph} {p : Near.Plan} {H n B : ℕ} {ε C : ℝ} {c : Cleanup}
  {X : Type} {K : Schedule.Kernel X Unit} {I : Schedule.Invariant X Unit}

def normalized (G : Graph) (q : Objective) := Reduction.H G q (default : Reduction.Work Source)
def perfectSide (G : Graph) := normalized G (cardBonus G.edges)
def freeSide (G : Graph) := normalized G ordinary
abbrev Prefixes (G : Graph) := Prefix (perfectSide G) × Prefix (freeSide G)

theorem norm (G : Graph) (q : Objective) : Normal (normalized G q) :=
  Reduction.wellFormed .. 

theorem small (G : Graph) (q : Objective) :
    (normalized G q).n ≤ 2*G.n ∧ (normalized G q).m ≤ 4*G.m :=
  Reduction.size .. 

theorem Verified.at {q : Objective} (h : Verified ε C K (normalized G q))
    (s : Double.Scratch) (a : Stream) :
    Reduction.goodAt (P.core K) G false (s,(),a) q := by
  unfold Reduction.goodAt
  rw [Reduction.H_eq G q (s,(),a) default]
  exact h.optimum a

variable (l : Verified ε C K (perfectSide G)) (r : Verified ε C K (freeSide G))

theorem program_value (K : Schedule.Kernel X Unit) (G : Graph) (s : Scratch) (a b : Stream) :
    ((P.program K).run G.input (state s a b)).val =
      ((Reduction.program (P.core K)).run (G.input,false,false) (state s a b)).val := by
  rw [Cmd.value,Cmd.value]; rfl

theorem unchanged (K : Schedule.Kernel X Unit) (G : Graph) (s : Scratch) (a b : Stream) :
    ∃ t : Scratch, ((P.program K).run G.input (state s a b)).val.2 = state t a b := by
  rw [Cmd.value]
  let w := (solve K G.input (state s a b)).2
  exact ⟨(w.1.1,w.2.1),rfl⟩

include l r

theorem execute (s : Scratch) (a b : Stream) :
    let y := (P.program K).run G.input (state s a b)
    Correct G y.val.1 ∧
      y.time ≤ cost K (perfectSide G) a + cost K (freeSide G) b + 10900*G.m+1600 := by
  obtain ⟨ok,h⟩ := Reduction.run (P.core K) G false false (state s a b)
    (l.at s.1 a) (r.at s.2 b)
  dsimp only
  rw [program_value]
  refine ⟨ok,?_⟩
  change (P.program K).time _ _ ≤ _
  rw [P.program_time]
  rw [Reduction.H_eq G _ (state s a b).1 default,
    Reduction.H_eq G _ (state s a b).2 default] at h
  change (Reduction.program (P.core K)).time (G.input,false,false) (state s a b) ≤
    (P.core K).time ((perfectSide G).input,false) ((),a) +
    (P.core K).time ((freeSide G).input,false) ((),b) + 10900*G.m+1600 at h
  unfold cost; omega

theorem independent (s t : Scratch) {a b a' b' : Stream}
    (e : cells (perfectSide G) a = cells (perfectSide G) a')
    (f : cells (freeSide G) b = cells (freeSide G) b') :
    let x := (P.program K).run G.input (state s a b)
    let y := (P.program K).run G.input (state t a' b')
    x.val.1 = y.val.1 ∧ x.time = y.time := by
  have l' := core_same K _ e
  have r' := core_same K _ f
  unfold perfectSide normalized at l'
  unfold freeSide normalized at r'
  rw [Reduction.H_eq G _ default (state s a b).1] at l'
  rw [Reduction.H_eq G _ default (state s a b).2] at r'
  obtain ⟨out,time⟩ := Reduction.program_eq (P.core K) (s:=state s a b) (state t a' b')
    l' r' (l.at s.1 a) (r.at s.2 b)
  dsimp only
  rw [program_value,program_value]
  refine ⟨out,?_⟩
  change (P.program K).time _ _ = (P.program K).time _ _
  rw [P.program_time,P.program_time]
  exact congrArg (· + 9) time

end
end GM.Fresh
