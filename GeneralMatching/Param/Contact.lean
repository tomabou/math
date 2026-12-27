import GeneralMatching.Param.Slope

/-! 傾きで場合分けすると同一のフローの台に対して価格等式が保たれる。
異なる乱数値で実装が異なる整数フローを選んでもよい。 -/
namespace GM.Param
open WM Directed
open WM.Flow (Changes)
noncomputable section

variable {T : Type} {S : Set T} {s : T → ℝ} {d : Changes} {B : ℕ}

def count (B : ℕ) := 2*B^3+1

structure Project (B : ℕ) (d : Changes) (l : T → Arcs) (x : T → Arc → ℕ)
    (p : T → Price) (k : T → Arc → ℤ) (s : T → ℝ) (S : Set T) : Prop where
  localCost : ∀ u ∈ S, Path d (l u) (x u) (p u)
  small : ∀ u ∈ S, (l u).length ≤ B
  cap : ∀ u ∈ S, ∀ i ∈ l u, x u i ≤ B^2
  trend : ∀ u ∈ S, ∀ i ∈ l u, |k u i| ≤ 1
  cross : ∀ u ∈ S, ∀ v ∈ S, Cross (l u) (p v) (k u) (s v-s u)

def Common (l : T → Arcs) (x : T → Arc → ℕ) (p : T → Price) (k : T → Arc → ℤ)
    (s : T → ℝ) (S : Set T) :=
  ∀ u ∈ S, ∀ v ∈ S, Contact (l u) (x u) (p v) (k u) (s v-s u)

theorem Project.cover {l : T → Arcs} {x : T → Arc → ℕ} {p : T → Price} {k : T → Arc → ℤ}
    (h : Project B d l x p k s S) : Cover S (count B) (Common l x p k s) := by
  let a u := slope (l u) (x u) (k u)
  let g u := (a u + (B^3:ℕ)).toNat
  have bound u (hu : u ∈ S) : |a u| ≤ (B^3:ℕ) :=
    slope_bound (h.small u hu) (h.cap u hu) (h.trend u hu)
  apply Cover.classify g
  · intro u hu
    have := abs_le.mp (bound u hu)
    unfold count g; omega
  · intro U sub _ eq u hu v hv
    have su := sub hu
    have sv := sub hv
    have same : a u = a v := by
      have := abs_le.mp (bound u su)
      have := abs_le.mp (bound v sv)
      have he := eq u hu v hv
      unfold g at he
      omega
    apply equal_slope (h.localCost u su) (h.localCost v sv) (j:=k v) same (h.cross u su v sv)
    rw [neg_sub]
    exact h.cross v sv u su

theorem Common.affine {l : T → Arcs} {x : T → Arc → ℕ} {p : T → Price} {k : T → Arc → ℤ}
    (h : Common l x p k s S) {u : T} (hu : u ∈ S) {i : Arc}
    (hi : i ∈ l u) (nz : x u i ≠ 0) :
    LinearOn s S (fun v => diff (p v) i) := by
  refine ⟨wt i - rise (k u i) (s u),k u i,fun v hv => ?_⟩
  dsimp only
  rw [h u hu v hv i hi nz]
  ext <;> simp [rise]
  ring

variable {q : ℕ} {l : Arcs} {x : Arc → ℕ} {p : Price}

theorem bounded_best (h : Ready q d l) :
    ∃ x, Directed.Best d l x ∧ ∀ i ∈ l, x i ≤ q^2 := by
  let plan : Near.Plan := ⟨1,le_rfl⟩
  obtain ⟨H,hh⟩ := Near.eventual plan
  obtain ⟨⟨z,opt,_⟩,_⟩ := solve_spec (hh _ (level_spec H q).1)
    (show 4*q ≤ 2^level H q by
      have := (level_spec H q).2.1
      unfold room at this; omega) h
  obtain ⟨p,r,hp⟩ := h.prices
  obtain ⟨x,bal,cap,le,second⟩ := FlowLP.truncate opt.bal h.cap hp
  have eq := le_antisymm le (opt.min _ bal)
  exact ⟨x,⟨⟨bal,fun y hy => le.trans (opt.min _ hy)⟩,
    fun y hy => (second eq).trans (opt.second _ hy)⟩,fun _ hi => cap _ (List.mem_toFinset.mpr hi)⟩

def pin (q : ℕ) (p : Price) (i : ℕ) : Weight := if i = q then 0 else p i
def active (x : Arc → ℕ) (i : Arc) := !(decide (x i = 0))
def residual (q : ℕ) (l : Arcs) (x : Arc → ℕ) := net q l (active x)

theorem active_spec (l : Arcs) (x : Arc → ℕ) : ExtraOf l x (active x) := by
  intro i _; simp [active]

theorem residual_path (h : Shape q l) (opt : Directed.Best d l x) (can : Canonical q l x p) :
    ∃ y, Path (supplies q) (residual q l x) y (pin q p) ∧
      ∀ i ∈ residual q l x, y i ≤ (room q)^2 := by
  have use := active_spec l x
  obtain ⟨y,best,cap⟩ := bounded_best (distance_ready h opt use)
  obtain ⟨r,feas,tight⟩ := price_exists best
  have can' := canonical h use best.bal feas tight
  have eq : ∀ i ≤ q, pin q p i = normal r q i := by
    intro i hi
    rcases hi.lt_or_eq with lt|e
    · rw [pin,if_neg lt.ne]
      exact can.unique can' opt opt _ lt
    · subst i; simp [pin,normal]
  refine ⟨y,⟨best.bal,fun i hi hy => ?_⟩,cap⟩
  have bound : src i ≤ q ∧ dst i ≤ q := by
    rcases mem_net.mp hi with ⟨a,ha,rfl⟩|⟨a,ha,_,rfl⟩|⟨v,hv,rfl⟩
    · exact ⟨(h.bounds _ ha).2.1.le,(h.bounds _ ha).2.2.1.le⟩
    · exact ⟨(h.bounds _ ha).2.2.1.le,(h.bounds _ ha).2.1.le⟩
    · exact ⟨hv.le,le_rfl⟩
  rw [eq _ bound.1,eq _ bound.2,normal_sub]
  exact tight _ hi hy

end
end GM.Param
