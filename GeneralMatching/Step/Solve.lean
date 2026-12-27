import GeneralMatching.Step.Bounds

/-! 同一の試行前状態とビット列全体に対する輸送解・価格の仕様。 -/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {c r z : ℕ → Money}


abbrev Answered := Colors × Twin.Result

def palette (n V : ℕ) (u : Stage) (s : Access) (w : GM.Edges) (r : Coins.Row) :=
  colors n V u s (Coins.bank n r) w
def formulas (n V : ℕ) (u : Stage) (s : Access) (w : GM.Edges) (r : Coins.Row) :=
  constraints n s u.1 (palette n V u s w r) w

def answer (p : Near.Plan) (n Q V D : ℕ) (u : Stage) (s : Access) (w : GM.Edges) (r : Coins.Row) :=
  Twin.solve p (n,Q,target n s u.1 D,formulas n V u s w r)

def line (p : Near.Plan) (n Q V D : ℕ) (u : Stage) (s : Access) (w : GM.Edges)
    (r : Coins.Row) : Answered :=
  (palette n V u s w r,answer p n Q V D u s w r)

variable {J : Graph} {s : Access} {p : Near.Plan} {v : GM.Edges}

structure Launch (J : Graph) (p : Near.Plan) (n Q D : ℕ) (u : Stage) (s : Access)
    (w v : GM.Edges) (F : Tree) (G : Network) (K : Cycles) (T N : Nodes) (m : Market)
    (y : ℕ → ℝ) (t : ℕ → ℕ) : Prop where
  limits : Limits J G w n Q
  current : Current n G u F K T N m y t D
  good : Near.Good p n
  pos : 0 < D
  cap : D ≤ Q
  tables : Tables n F N t s
  rows : Catalog (outsideSet F G) (edgeValue G) v

theorem Current.launch (h : Current n G u F K T N m y t D) (g : Limits J G w n Q)
    (good : Near.Good p n) (pos : 0 < D) (cap : D ≤ Q) :
    Launch J p n Q D u (access n u) w (cutEdges n (access n u).2.1 w) F G K T N m y t :=
  ⟨g,h,good,pos,cap,h.access_ok g.size,cutEdges_ok h.base.toDesign
    (h.access_ok g.size).top g.input⟩

namespace Launch
variable (a : Launch J p n Q D u s w v F G K T N m y t)
include a

theorem length : v.length ≤ Q :=
  a.rows.bound fun _ he => mem_range.mp (a.limits.size.edges (mem_outside.mp he).1)

theorem root_count : s.2.2.2.length ≤ Q :=
  a.tables.roots.bound fun _ hi =>
    (mem_range.mp (a.current.space (F.roots hi))).trans_le a.limits.size.small

theorem nodes : ∀ i ∈ F.branch \ N, i < 2*J.n :=
  fun _ hi => mem_range.mp (a.limits.node_ids a.current.space (F.branch_sub (mem_sdiff.mp hi).1))

theorem paints (x : Coins.Draw J) :
    Painted n F G (dyedCost F G T (F.branch \ N) J.n (Coins.sample x))
      (tint (F.branch \ N) y (Coins.sample x)) (palette n J.n u s v (Coins.row x)) :=
  a.current.paint a.limits.size (a.limits.node_ids a.current.space)
    (fun _ he => mem_range.mpr (a.limits.edge_ids _ he)) (a.limits.noise x) a.tables a.rows

theorem formula (x : Coins.Draw J) :
    Rows F G (dyedCost F G T (F.branch \ N) J.n (Coins.sample x))
      (tint (F.branch \ N) y (Coins.sample x)) (formulas n J.n u s v (Coins.row x)) :=
  (a.paints x).rows a.current.base.toDesign a.current.order a.tables
    (a.limits.size.room a.current.space) a.rows

theorem goal : Target F D (weight F N t) (target n s u.1 D) :=
  target_ok a.tables a.current.order (a.limits.size.room a.current.space)

theorem feasible (x : Coins.Draw J) :
    Twin.Shape Q (target n s u.1 D) (formulas n J.n u s v (Coins.row x)) := by
  obtain ⟨_,span⟩ := a.limits.perfect
  exact a.goal.shape (a.formula x) (a.current.base.draw a.nodes a.limits.edge_ids x).dual
    span (a.limits.rows a.current.space) a.cap (fun _ hi => a.current.small_weight a.limits.size hi)

theorem trial : Trial J F G K T (F.branch \ N) y D (weight F N t) Q (target n s u.1 D)
    (fun x => formulas n J.n u s v (Coins.row x))
    (fun x => answer p n Q J.n D u s v (Coins.row x)) :=
  ⟨a.current.base,a.limits.rows a.current.space,a.limits.radius,a.nodes,a.limits.edge_ids,
    a.pos,fun _ _ => positive_weight ..,a.goal,a.formula,
    fun x => (Twin.solve_spec a.good a.limits.big (a.feasible x)).1⟩

end Launch
end
end GM

