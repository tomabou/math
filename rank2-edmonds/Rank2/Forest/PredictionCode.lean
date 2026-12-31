import Rank2.Forest.TwoCode
import Rank2.Forest.Products

/-! Evaluation of (14) and of all predicted rows from the accessible
edge blocks. Each operation on scalar values and arrays is explicit. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.PredictionCode
open Code Run Internal TwoCode PathCode Products

structure Access (A : Wire) (m : ℕ) where
  parents : Code A (Parent m)
  root : Fin m → Code A Flag
  vertex : Fin m → VecP A
  ancestor : Fin m → VecP A
  down : Fin m → MatP A
  up : Fin m → MatP A

variable {A : Wire} {K : Type} [Field K] [DecidableEq K] {m w u : ℕ}
    {g : Gauge K} {p : Fin m → Fin m} {b : Right m K} {C : Mid m K}
    {D : Access A m} {x : A K}

structure Ready (g : Gauge K) (D : Access A m) (x : A K)
    (p : Fin m → Fin m) (C : Mid m K) (b : Right m K) (w u : ℕ) : Prop where
  parents : Meets (D.parents.run (height g) x) p w u
  root : ∀ i, Meets ((D.root i).run (height g) x) (decide (p i = i)) w u
  vertex : ∀ i, V g (D.vertex i) x (col b i) w u
  ancestor : ∀ i, V g (D.ancestor i) x (col b (p i)) w u
  down : ∀ i, TwoCode.Mat g (D.down i) x (block C (p i) i) w u
  up : ∀ i, TwoCode.Mat g (D.up i) x (block C i (p i)) w u

def label (p : Fin m → Fin m) (C : Mid m K) (b : Right m K) (i : Fin m) : K :=
  if p i = i then 1 else -orient C b (p i) i / orient C b i (p i)

def labels (D : Access A m) : Code A (Point m) :=
  .tab fun i => .cond (D.root i) (.lit true)
    (ratio (D.ancestor i) (D.down i) (D.vertex i) (D.up i))

def table (D : Access A m) (n : ℕ) : Code A (Registers m) :=
  .seq (.pair D.parents (labels D)) (fill m n)

def tableWork (m n w : ℕ) := w + m*(21*w+25) + n*(m*13)
def tableHeight (n u : ℕ) := 2^n*(20*u+51)

def values (p : Fin m → Fin m) (C : Mid m K) (b : Right m K) (n : ℕ) :=
  accumulated p (label p C b) n

omit [DecidableEq K] in
theorem labels_agree {B : Support m} {T : Tree B}
    (hp : ∀ i, B i = true → p i = T.parent i) :
    Labels T C b p (label p C b) := by
  refine ⟨hp,?_,?_⟩
  · simp [label,hp _ T.mem,T.rooted]
  · intro i hi hn
    simp [label,hp _ hi,T.edge_ne hi hn,Tree.ratio]

theorem Ready.one_label (h : Ready g D x p C b w u) (i : Fin m) :
    Gives g (.cond (D.root i) (.lit true)
      (ratio (D.ancestor i) (D.down i) (D.vertex i) (D.up i)))
      x (label p C b i) (21*w+23) (20*u+49) := by
  have l := orient_gives (h.ancestor i) (h.down i) (h.vertex i)
  have r := orient_gives (h.vertex i) (h.up i) (h.ancestor i)
  have hc := ((Gives.zero g x).sub l).divide r
  rw [zero_sub] at hc
  have hbranch : Gives g (if decide (p i = i) then .lit true else
        ratio (D.ancestor i) (D.down i) (D.vertex i) (D.up i))
      x (label p C b i) (20*w+22) (20*u+49) := by
    unfold label
    by_cases he : p i = i
    · rw [ite_eq_left (decide_eq_true he),ite_eq_left he]
      exact (Gives.one g x).weaken (by omega) (by omega)
    · rw [ite_eq_right (by simp [he]),ite_eq_right he]
      exact hc.weaken (by omega) (by omega)
  exact ⟨(cond_meets (h.root i) hbranch.meets).weaken (by omega) (by omega),hbranch.small⟩

theorem Ready.labels_meets (h : Ready g D x p C b w u) :
    Meets ((labels D).run (height g) x) (label p C b) (m*(21*w+25)) (20*u+49) := by
  have he := Code.tab_meets fun i => (h.one_label i).meets
  rw [Fintype.card_fin] at he
  exact he

theorem Ready.table_meets (h : Ready g D x p C b w u) (n : ℕ) :
    Meets ((table D n).run (height g) x) (above p n,values p C b n)
      (tableWork m n w) (tableHeight n u) := by
  have he := seq_meets (pair_meets h.parents h.labels_meets)
    (fill_meets (fun i => (h.one_label i).small) p n)
  rw [show 20*u+49+2=20*u+51 by omega] at he
  have hh := Nat.le_mul_of_pos_left (20*u+51) (Nat.one_le_pow n 2 (by decide))
  exact he.weaken le_rfl (by unfold tableHeight; omega)

def rows (D : Access A m) : Code (Both A (Registers m)) (Table (Fin m) (Point 2)) :=
  .tab fun i => .tab fun j =>
    rowP ((Code.snd.seq .snd).atIdx i) (fun k => .seq .fst (D.vertex i k)) j

def predict (D : Access A m) (n : ℕ) : Code A (Table (Fin m) (Point 2)) :=
  .keep (table D n) (rows D)

def measured (p : Fin m → Fin m) (C : Mid m K) (b : Right m K) (n : ℕ)
    (i : Fin m) (j : Fin 2) := values p C b n i * perp (col b i) () j

def rowWork (m w : ℕ) := m*(2*(w+7)+2)

theorem Ready.rows_meets (h : Ready g D x p C b w u) (n : ℕ) :
    Meets ((rows D).run (height g) (x,(above p n,values p C b n))) (measured p C b n)
      (rowWork m w) (tableHeight n u + u + 7) := by
  let y : Both A (Registers m) K := (x,above p n,values p C b n)
  have hrow (i : Fin m) (j : Fin 2) : Meets
      ((rowP ((Code.snd.seq .snd).atIdx i) (fun k => .seq .fst (D.vertex i k)) j).run
        (height g) y) (measured p C b n i j) (w+5) (tableHeight n u + u + 7) := by
    have hy : Gives g ((Code.snd.seq .snd).atIdx i) y (values p C b n i) 2 (tableHeight n u) :=
      ⟨by simp [y,run,Meets,atIdx,step,Run.pure],
        (Nat.le_add_right _ 2).trans
          (accumulated_height (fun i => (h.one_label i).small) p n i)⟩
    have hv : V g (fun k => .seq .fst (D.vertex i k)) y (col b i) w u := by
      intro k
      have he : Meets ((Code.fst (B := Registers m)).run (height g) y) x 0 0 := by
        simp [y,run,Meets,Run.pure]
      simpa using Gives.seq he (h.vertex i k)
    exact ((rowP_gives hy hv j).weaken (by omega : 2+w+3 ≤ w+5) le_rfl).meets
  have he := Code.tab_meets fun i => Code.tab_meets (hrow i)
  simp only [Fintype.card_fin] at he
  exact he

theorem Ready.predict_meets (h : Ready g D x p C b w u) (n : ℕ) :
    Meets ((predict D n).run (height g) x) (measured p C b n)
      (tableWork m n w + rowWork m w) (tableHeight n u + u + 7) :=
  (keep_meets (h.table_meets n) (h.rows_meets n)).weaken le_rfl (by omega)

omit [DecidableEq K] in
theorem measured_eq {B : Support m} {T : Tree B} {n : ℕ}
    (hp : ∀ i, B i = true → p i = T.parent i)
    (hn : m ≤ 2^n) {i : Fin m} (hi : B i = true) (j : Fin 2) :
    measured p C b n i j = row (T.predicted C b) i () j := by
  rw [measured,values,(labels_agree hp).result n hn hi,T.predicted_row C b hi,
    Matrix.smul_apply,smul_eq_mul]

end Rank2.Forest.PredictionCode
