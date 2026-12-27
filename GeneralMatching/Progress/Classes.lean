import GeneralMatching.Progress.Remove

/-! 旧根の P,Q,Z 分類。Q は P から 2L 以上受ける根だけで判定できる。 -/
namespace GM
open Finset Move
noncomputable section

def upSet (F : Tree) (b : ℕ → Money) := F.R.filter fun i => 0 < b i
def side (F : Tree) (S : Nodes) := S.biUnion F.D
def flow (F : Tree) (G : Network) (x : ℕ → ℕ) (S T : Nodes) :=
  traffic G.toEnds (outsideSet F G) x S T
def fromP (F : Tree) (G : Network) (b : ℕ → Money) (x : ℕ → ℕ) (i : ℕ) :=
  flow F G x (F.D i) (side F (upSet F b))
def downSet (F : Tree) (G : Network) (L : ℕ) (b : ℕ → Money) (x : ℕ → ℕ) :=
  F.R.filter fun i => i ∉ upSet F b ∧ 2*L ≤ fromP F G b x i

def steady (F : Tree) (r : ℕ → Money) (i : ℕ) := ∀ j ∈ F.D i, r j = 0

def newcomers (F : Tree) (y b r : ℕ → Money) := kept F (updated F y b r)
def exposed (F : Tree) (y b r : ℕ → Money) := F.exposed (newcomers F y b r)
def nextGraph (F : Tree) (G : Network) (y b r : ℕ → Money) :=
  G.toEnds.rename (newTop F (newcomers F y b r))
def nextEdges (F : Tree) (G : Network) (c y b r : ℕ → Money) :=
  (observe F G c (updated F y b r)).2

variable {F : Tree} {G : Network} {S T V : Nodes} {L : ℕ} {x : ℕ → ℕ}
  {c y b r : ℕ → Money} {i j a d : ℕ} {u : Dart}

@[simp] theorem mem_upSet : i ∈ upSet F b ↔ i ∈ F.R ∧ 0 < b i := mem_filter
theorem up_sub (F : Tree) (b : ℕ → Money) : upSet F b ⊆ F.R := filter_subset _ _

@[simp] theorem mem_downSet : i ∈ downSet F G L b x ↔
    i ∈ F.R ∧ i ∉ upSet F b ∧ 2*L ≤ fromP F G b x i := mem_filter

theorem down_sub (F : Tree) (G : Network) (L : ℕ) (b : ℕ → Money) (x : ℕ → ℕ) :
    downSet F G L b x ⊆ F.R := filter_subset _ _

theorem class_dis (F : Tree) (G : Network) (L : ℕ) (b : ℕ → Money) (x : ℕ → ℕ) :
    Disjoint (upSet F b) (downSet F G L b x) :=
  disjoint_left.mpr fun _ hu hd => (mem_downSet.mp hd).2.1 hu

theorem side_in (h : S ⊆ F.R) (hi : i ∈ side F S) : i ∈ F.I := F.forest.bi_sub h hi

theorem side_top (h : S ⊆ F.R) (hi : i ∈ side F S) : F.top i ∈ S := by
  obtain ⟨a,ha,t⟩ := mem_biUnion.mp hi
  rw [Tree.top_eq (h ha) t]
  exact ha

theorem side_of (hi : i ∈ F.I) (ht : F.top i ∈ S) : i ∈ side F S :=
  mem_biUnion.mpr ⟨_,ht,Tree.located hi⟩

theorem side_iff (h : S ⊆ F.R) (hi : i ∈ F.I) : i ∈ side F S ↔ F.top i ∈ S :=
  ⟨side_top h,side_of hi⟩

theorem side_dis (h : S ⊆ F.R) (k : T ⊆ F.R) (d : Disjoint S T) :
    Disjoint (side F S) (side F T) := join_disjoint F.forest.sep h k d

theorem flow_parts {p : ℕ → Nodes} (part : Parts V S p) (F : Tree) (G : Network) (x : ℕ → ℕ)
    (T : Nodes) :
    flow F G x V T = ∑ i ∈ S, flow F G x (p i) T := traffic.parts part ..

theorem flow_side (h : S ⊆ F.R) (G : Network) (x : ℕ → ℕ) (T : Nodes) :
    flow F G x (side F S) T = ∑ i ∈ S, flow F G x (F.D i) T :=
  flow_parts (F.forest.of_subset h) ..

theorem flow_symm (F : Tree) (G : Network) (x : ℕ → ℕ) (S T : Nodes) :
    flow F G x S T = flow F G x T S := traffic.symm ..

theorem load_parts {p : ℕ → Nodes} (part : Parts V S p) (g : Ends) (E : Nodes) (x : ℕ → ℕ) :
    load g E x V = ∑ i ∈ S, load g E x (p i) := by
  let U := (darts E).image g.head
  have eq (A) : traffic g E x A U = load g E x A :=
    traffic.all (fun _ h _ _ => mem_image_of_mem _ h)
  rw [←eq,traffic.parts part]
  exact sum_congr rfl fun _ _ => eq _

theorem side_volume (h : S ⊆ F.R) (G : Network) (x : ℕ → ℕ) :
    load G.toEnds (outsideSet F G) x (side F S) = ∑ i ∈ S, volume F G x i :=
  load_parts (F.forest.of_subset h) ..

theorem load_bound (h : S ⊆ F.R) (cap : ∀ i ∈ S, volume F G x i ≤ L) :
    load G.toEnds (outsideSet F G) x (side F S) ≤ L*S.card := by
  rw [side_volume h]
  simpa [Nat.mul_comm] using sum_le_card_nsmul S (volume F G x) L cap

end
end GM
