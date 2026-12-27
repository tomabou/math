import BDExtension
import LASolve
import WSJourney

/-!
# Deterministic rank computation

Form the two block matrices once. A phase uses the cumulative point to
evaluate the original pencil. It produces a new point only if its numerical
rank is larger. Inactive passes are allowed, so the outer loop has exactly
as many iterations as the pencil has columns.

The functions in this file give mathematical specifications. The files
AlgorithmData, AlgorithmCost and Main produce the closed programs. In
particular, all appearances of numerical rank are implemented by LA.solve.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.Algorithm

variable {F : Type} [Field F] {r c n d g L : ℕ}

abbrev Mat (r c : ℕ) (F : Type) := Matrix (Fin r) (Fin c) F
abbrev Coeff (r c n : ℕ) (F : Type) := Fin n → Mat r c F
abbrev Input (r c n : ℕ) (F : Type) := Mat r c F × Coeff r c n F
abbrev Blocks (d r c n : ℕ) (F : Type) :=
  Matrix (Fin r) (Row d n) F × Matrix (Row d n) (Fin c) F
abbrev Context (d r c n g : ℕ) (F : Type) :=
  (Input r c n F × (Fin g → F)) × Blocks d r c n F

def Valid (d : ℕ) (p : Input r c n F) : Prop := ∀ i, (p.2 i).rank ≤ d

def target (p : Input r c n F) := commRank (pencilMatrix p.1 p.2)
def atVal (p : Input r c n F) (x : Point n F) := value p.1 p.2 x

/-- Store the rank factorizations consecutively in the block coordinates. -/
def stack (d : ℕ) (B : Coeff r c n F) : Blocks d r c n F :=
  (Matrix.of fun i j => (LA.solve d (B j.1)).U i j.2,
   Matrix.of fun i j => (LA.solve d (B i.1)).V i.2 j)

def asUpdate (w : Blocks d r c n F) :
    Update d n F (Fin c → F) (Fin r → F) :=
  ⟨Matrix.toLin' w.1,Matrix.toLin' w.2⟩

theorem stack_mul {B : Coeff r c n F} (h : ∀ i, (B i).rank ≤ d) (x : Point n F) :
    (stack d B).1 * drive d x * (stack d B).2 = ∑ i, x i • B i := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have e := congrArg (fun M : Mat r c F => M a b) (LA.solve_factor (h i))
  change ((LA.solve d (B i)).U * (LA.solve d (B i)).V) a b = B i a b at e
  rw [Matrix.mul_apply] at e
  simp only [drive,Matrix.mul_diagonal,stack,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    ← e,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm _ (x i),mul_assoc]

theorem stack_factors {p : Input r c n F} (h : Valid d p) :
    Factors (asUpdate (stack d p.2)) (fun i => Matrix.toLin' (p.2 i)) := by
  intro x y
  have e := congrArg Matrix.toLin' (stack_mul h x)
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul,map_sum] at e
  simp only [map_smul] at e
  have u := LinearMap.congr_fun e y
  rw [LinearMap.sum_apply] at u
  exact u

def pivot (M : Mat r c F) : Mat c r F := (LA.solve 0 M).G

theorem pivot_ok (M : Mat r c F) :
    Pivot (Matrix.toLin' M) (Matrix.toLin' (pivot M)) := by
  have e := congrArg Matrix.toLin' (LA.solve_inner 0 M)
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul] at e
  exact LinearMap.congr_fun e

def project (w : Blocks d r c n F) (M : Mat r c F) : ℕ × Data d n F :=
  (M.rank, flatMat (-(w.2 * (pivot M * w.1))))

theorem project_eq (w : Blocks d r c n F) (M : Mat r c F) :
    (project w M).2 = (asUpdate w).core (Matrix.toLin' (pivot M)) := by
  simp only [project,asUpdate,Update.core,array,map_neg,LinearMap.toMatrix'_comp,
    LinearMap.toMatrix'_toLin']

def trial (p : Input r c n F) (k : ℕ) (w y : Point n F) : Bool :=
  decide (k < (atVal p (w+y)).rank)

/-- Test the entire translated grid. Retain the old point on failure. -/
def select (L : ℕ) (p : Input r c n F) (grid : Fin g → F)
    (k : ℕ) (x w : Point n F) : Point n F :=
  (WS.findSmall L grid (trial p k w)).elim x (fun y => w+y)

def phase (s : Budget d) (L : ℕ) (q : Context d r c n g F) (x : Point n F) : Point n F :=
  let a := project q.2 (atVal q.1.1 x)
  let z := WS.saturate s L q.1.2 a.2
  select L q.1.1 q.1.2 a.1 x (x+z)

def assemble (d : ℕ) (p : Input r c n F) (grid : Fin g → F) : Context d r c n g F :=
  ((p,grid),stack d p.2)

def answer (s : Budget d) (L : ℕ) (p : Input r c n F) (grid : Fin g → F) : ℕ :=
  (atVal p ((phase s L (assemble d p grid))^[c] 0)).rank

theorem eval_add (p : Input r c n F) (x y : Point n F) :
    atVal p (x+y) = value (atVal p x) p.2 y := by
  simp only [atVal,value,Pi.add_apply,add_smul,Finset.sum_add_distrib,add_assoc]

theorem atVal_le (p : Input r c n F) (x : Point n F) :
    (atVal p x).rank ≤ target p := by
  simpa only [atVal,target,pencil_at] using point_le_comm (pencilMatrix p.1 p.2) x

variable [Infinite F] {s : Budget d} {grid : Fin g → F}

theorem no_rise {p : Input r c n F} (h : Valid d p)
    {x z : Point n F}
    (hit : Hitter (project (stack d p.2) (atVal p x)).2 1 L (WS.grid grid) z)
    (stop : WS.findSmall L grid (trial p (atVal p x).rank (x+z)) = none) :
    (atVal p x).rank = target p := by
  apply le_antisymm (atVal_le p x)
  obtain ⟨u,hu⟩ := comm_attained (pencilMatrix p.1 p.2)
  rw [pencil_at] at hu
  change (atVal p u).rank = target p at hu
  rw [← hu]
  by_contra! better
  have fac := stack_factors h
  rw [show u = x+(u-x) by abel,eval_add,fac.eval_rank,rank_eq] at better
  rw [project_eq] at hit
  obtain ⟨y,hy,ry⟩ := (Update.improve_iff (pivot_ok (atVal p x)) hit).mp ⟨_,better⟩
  apply WS.findSmall_none.mp stop
  refine ⟨y,hy,decide_eq_true ?_⟩
  rw [add_assoc,eval_add,fac.eval_rank,rank_eq]
  exact ry

theorem phase_spec (cover : Covers s 1 L) (big : limit s n 1 < (WS.grid grid).card)
    {p : Input r c n F} (h : Valid d p) (x : Point n F) :
    let y := phase s L (assemble d p grid) x
    (y = x ∧ (atVal p x).rank = target p) ∨ (atVal p x).rank < (atVal p y).rank := by
  let D := (project (stack d p.2) (atVal p x)).2
  let z := WS.saturate s L grid D
  change (select L p grid (atVal p x).rank x (x+z) = x ∧ _) ∨
    _ < (atVal p (select L p grid (atVal p x).rank x (x+z))).rank
  unfold select
  cases e : WS.findSmall L grid (trial p (atVal p x).rank (x+z)) with
  | none =>
    obtain ⟨k,t⟩ := WS.saturate_ok s L grid D
    exact Or.inl ⟨rfl,no_rise h (t.hits cover big) e⟩
  | some y => exact Or.inr (of_decide_eq_true (WS.findSmall_some e).2)

theorem iterate_correct (cover : Covers s 1 L) (big : limit s n 1 < (WS.grid grid).card)
    {p : Input r c n F} (h : Valid d p) (k : ℕ) (x : Point n F)
    (room : c ≤ (atVal p x).rank + k) :
    (atVal p ((phase s L (assemble d p grid))^[k] x)).rank = target p := by
  induction k generalizing x with
  | zero =>
    change (atVal p x).rank = _
    have ub : target p ≤ c := Matrix.rank_le_width _
    exact le_antisymm (atVal_le p x) (by omega)
  | succ k ih =>
    rcases phase_spec cover big h x with ⟨fixed,done⟩ | better
    · rw [Function.iterate_fixed fixed]
      exact done
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem answer_correct (cover : Covers s 1 L) (big : limit s n 1 < (WS.grid grid).card)
    {p : Input r c n F} (h : Valid d p) : answer s L p grid = target p :=
  iterate_correct cover big h c 0 (Nat.le_add_left _ _)

end BoundedRank.Algorithm
