import FastLDMI.Arms.DNS.Levels
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Mark the high-degree roots, or use a single anchor -/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable {root : V → Bool} {F H : V → Stamp V} {v : V}
variable [DecidableEq K]


def anyHigh (adj : V → List V) (a : ℕ) : List V → Measured Bool
  | [] => ⟨false,steps [.read,.jump,.write]⟩
  | i :: l =>
    let u := anyHigh adj a l
    ⟨decide (3*a < (adj i).length) || u.result,u.time+
      steps [.read,.jump,.read,.jump,.read,.read,.mul,.read,.read,.jump,.read,.read,.jump,.write]⟩

omit [DecidableEq V] in
theorem anyHigh_true (adj : V → List V) (a : ℕ) (l : List V) :
    (anyHigh adj a l).result = true ↔ ∃ i ∈ l, 3*a < (adj i).length := by
  induction l <;> simp [anyHigh, *]

omit [DecidableEq V] in
theorem anyHigh_time (adj : V → List V) (a : ℕ) (l : List V) :
    (anyHigh adj a l).time = 3+14*l.length := by
  induction l <;> simp [anyHigh,steps, *]
  omega

def isRoot (adj : V → List V) (a : ℕ) (v : V) (e : Bool) (i : V) : Measured Bool :=
  ⟨decide (3*a < (adj i).length) || ((!e) && decide (i = v)),
    steps [.read,.read,.mul,.read,.read,.read,.jump,.read,.jump,.read,.read,.jump,.read,
      .jump,.read,.jump,.write]⟩

def sources (adj : V → List V) (a : ℕ) (v : V) (l : List V) : Measured (V → Bool) :=
  let m := anyHigh adj a l
  let e := scatter (fun _ => false) (isRoot adj a v m.result) l
  ⟨e.result,m.time+e.time+steps [.read,.read,.jump,.read,.read,.jump,.write]⟩

structure Roots (B : Matrix V V K) (s : Finset V) (a : ℕ) (root : V → Bool) : Prop where
  one : ∃ i ∈ s, root i = true
  bound : ∀ i ∈ s, root i = false → degree B s i ≤ 3*a
  shape : (∀ i ∈ s, root i = true → 3*a < degree B s i) ∨
    (∃ v ∈ s, ∀ i ∈ s, root i = true → i = v)

theorem sources_ok (q : Cached B s a adj) (v₀ : v ∈ s) (e : l.toFinset = s) :
    Roots B s a (sources adj a v l).result := by
  have m (i : V) : i ∈ l ↔ i ∈ s := by rw [← List.mem_toFinset,e]
  have w (i : V) (p : i ∈ s) :
      (sources adj a v l).result i = true ↔
      3*a < degree B s i ∨ (anyHigh adj a l).result = false ∧ i = v := by
    simp only [sources,scatter_at _ _ ((m i).mpr p),isRoot,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,q.high p,Bool.not_eq_true']
  have b : ∀ i ∈ s, (sources adj a v l).result i = false → degree B s i ≤ 3*a := by
    intro i p y
    exact le_of_not_gt (fun z => by have h := (w i p).mpr (Or.inl z);rw [y] at h;contradiction)
  cases y : (anyHigh adj a l).result with
  | false =>
    refine ⟨⟨v,v₀,(w _ v₀).mpr (Or.inr ⟨y,rfl⟩)⟩,b,Or.inr ⟨v,v₀,?_⟩⟩
    intro i p u
    rcases (w i p).mp u with d|d
    · have h := (anyHigh_true adj a l).mpr ⟨i,(m i).mpr p,(q.high p).mpr d⟩
      rw [y] at h;contradiction
    exact d.2
  | true =>
    obtain ⟨i,p,z⟩ := (anyHigh_true _ _ _).mp y
    have t := (m i).mp p
    refine ⟨⟨i,t,(w _ t).mpr (Or.inl ((q.high t).mp z))⟩,b,Or.inl ?_⟩
    intro j r u
    exact ((w j r).mp u).resolve_right (by simp [y])

theorem sources_time (adj : V → List V) (a : ℕ) (v : V) (l : List V) :
    (sources adj a v l).time ≤ 13+41*l.length := by
  have p := scatter_time (fun _ => false) (isRoot adj a v (anyHigh adj a l).result) l
    (n := 17) (by intros;exact le_rfl)
  simp only [sources,anyHigh_time,steps,List.length_cons,List.length_nil]
  omega

def row (mate : V → V) (adj : V → List V) (i : V) := mate i :: adj i

structure Sparse (h : V → V) (B : Matrix V V K) (s : Finset V)
    (root : V → Bool) (N : V → List V) (a : ℕ) : Prop where
  alt : Alt B
  bounded : ∀ i ∈ s, root i = false → (N i).length ≤ 3*a+1
  near : ∀ i ∈ s, root i = false → ∀ j, j ∈ N i ↔ j ∈ s ∧ Near h B i j

theorem sparse_rows (g : Roots B s a root) (u : Partners h s mate) (w : Whole h s)
    (z : Alt B) (t : Cached B s a adj) : Sparse h B s root (row mate adj) a := by
  refine ⟨z,?_,?_⟩
  · intro i p q
    rw [row,List.length_cons,t.len p]
    have y := g.bound _ p q
    omega
  intro i p q j
  rw [row,List.mem_cons,t.exact p (g.bound i p q)]
  constructor
  · rintro (rfl|⟨y,c⟩)
    · exact ⟨u.mem w p,Ne.symm (u.other _ p),Or.inl (u.link _ p).symm⟩
    exact ⟨y,Near.nonzero z c⟩
  rintro ⟨y,t⟩
  rcases t.2 with e|e
  · exact Or.inl ((u.two p e.symm).resolve_left (Ne.symm t.1))
  exact Or.inr ⟨y,e⟩

end FastLDMI.Arms.DNS
