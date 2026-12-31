import Rank2.Internal.Gate

/-! Reading small normalized submatrices from the prepared raw
surface. The ambient size never enters the probe work. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Gate
open Frag Bundle Prepared Surface
open Forest (Tree)

variable {A : Wire} {K : Type} [Field K] [DecidableEq K] {m d h k : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K} {T : Tree (Support.all m)}
    {x : A K} {g : Gauge K} {z : Fin d → K} {p : Code A (Prepared d m)}
    {σ : Fin k → SiteAddr A m} {τ : Fin k → Fin m}

def access (p : Code A (Prepared d m)) (σ : Fin k → SiteAddr A m) : Code A (Instance k) :=
  Read.data (Read.dense ((p.seq .snd).seq .fst)) ((p.seq .snd).seq .snd) σ

theorem low (hp : Prepared.Valid g h z T a C b) :
    Low g h (Prepared d m) (packet z T a C b) := by
  obtain ⟨ha,hC,hb⟩ := hp.small.2.2
  exact ⟨hp.small,(Dense.load_ok ha hC hb hp.wide).low,fun _ _ => trivial⟩

theorem access_ok (hp : Prepared.Valid g h z T a C b)
    (hv : Peek g p x (packet z T a C b)) (hs : Addresses g σ x τ) :
    Cost g (access p σ) x (subL τ a,subB τ C,subR τ b) (Read.dataW k 42) h := by
  have hf := Read.dense_ok (hv.right.left.cost (h := h) (low hp).2.1)
  have hl := hv.right.right.cost (h := 0) (fun _ _ => trivial)
  exact Read.data_ok hf hl hs

def cross (d m : ℕ) : Query (Prepared d m) m :=
  let s : Code (Both (Prepared d m) (Quad m)) (Quad m) := .snd
  .seq (access .fst ![(s.seq .fst).seq .fst,(s.seq .fst).seq .snd,
    (s.seq .snd).seq .fst,(s.seq .snd).seq .snd]) probe

def edgeTest (d : ℕ) (i j : Fin m) : Code (Prepared d m) Flag :=
  .seq (access .arg ![.addr i,.addr j]) edge

def matrix (d m : ℕ) : Code (Prepared d m) (Edges m) :=
  .tab (fun i => .tab (edgeTest d i))

def crossW := Read.dataW 4 42 + cap probe
def edgeW := Read.dataW 2 42 + cap edge
def matrixW (m : ℕ) := m*(m*(edgeW+2)+2)
def scaleH (h : ℕ) := max h (max (cap probe*(h+1)) (cap edge*(h+1)))

theorem cross_ok (hp : Prepared.Valid g h z T a C b) (he : Alternates (Rect.normal a C b)) :
    Cut.Valid g (cross d m) (packet z T a C b) (web (Rect.normal a C b) he) crossW (scaleH h) := by
  refine ⟨(low hp).mono (le_max_left ..),?_⟩
  intro i j u v
  have hl := Peek.fst (A := Prepared d m) (B := Quad m) g (packet z T a C b) ((i,j),u,v)
  have hr := Peek.snd (A := Prepared d m) (B := Quad m) g (packet z T a C b) ((i,j),u,v)
  let s : Code (Both (Prepared d m) (Quad m)) (Quad m) := .snd
  have hs : Addresses g ![(s.seq .fst).seq .fst,(s.seq .fst).seq .snd,
      (s.seq .snd).seq .fst,(s.seq .snd).seq .snd] (packet z T a C b,(i,j),u,v) ![i,j,u,v] := by
    intro t
    fin_cases t
    · exact (hr.left.left.cost (h := 0) trivial).weaken (by decide) le_rfl
    · exact (hr.left.right.cost (h := 0) trivial).weaken (by decide) le_rfl
    · exact (hr.right.left.cost (h := 0) trivial).weaken (by decide) le_rfl
    · exact (hr.right.right.cost (h := 0) trivial).weaken (by decide) le_rfl
  have hh := (access_ok hp hl hs).fixed probe
  exact ⟨_,hh.weaken le_rfl (max_le_max le_rfl (le_max_left ..)),ev_probe ![i,j,u,v]⟩

theorem edge_ok (hp : Prepared.Valid g h z T a C b) (i j : Fin m) :
    Tests g (edgeTest d i j) (packet z T a C b) (Rect.normal a C b i j 1 0 ≠ 0)
      edgeW (scaleH h) := by
  have hl := Peek.arg (A := Prepared d m) g (packet z T a C b)
  have hs : Addresses g ![.addr i,.addr j] (packet z T a C b) ![i,j] := by
    intro t
    fin_cases t
    · exact (Cost.addr g (A := Prepared d m) (packet z T a C b) i).weaken (by decide) le_rfl
    · exact (Cost.addr g (A := Prepared d m) (packet z T a C b) j).weaken (by decide) le_rfl
  have hh := (access_ok hp hl hs).fixed edge
  exact ⟨_,hh.weaken le_rfl (max_le_max le_rfl (le_max_right ..)),ev_edge ![i,j]⟩

theorem matrix_ok (hp : Prepared.Valid g h z T a C b) (he : Alternates (Rect.normal a C b)) :
    Cost g (matrix d m) (packet z T a C b) (adj (web (Rect.normal a C b) he))
      (matrixW m) (scaleH h) := by
  have hh := Cost.table (I := Fin m) (B := Mask m)
    (v := adj (web (Rect.normal a C b) he)) (fun i =>
      tab_mask (S := {j | Rect.normal a C b i j 1 0 ≠ 0}) (edge_ok hp i))
  rw [Fintype.card_fin] at hh
  exact hh

end Rank2.Internal.Cut.Gate

