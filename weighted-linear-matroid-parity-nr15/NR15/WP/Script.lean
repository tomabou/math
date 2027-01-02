import NR15.WP.Heap

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Atlas
variable {p q o : Atlas R V A}

/-- The upper bound is exclusive. A direct reference retains its
column number. An arithmetic reference retains the computed vector. -/
abbrev Ref (F : Type) := (Bool × ℕ) × ℕ × Mem F
def raw (v : Col F) (u : ℕ) : Ref F := ((false,0),u,v)
def direct (F : Type) [Field F] (i : ℕ) : Ref F :=
  ((true,i),i,fun _ => 0)

def readAt (A : Columns F) (x : Ref F) (k : ℕ) :=
  if k < x.2.1 then if x.1.1 then A x.1.2 k else x.2.2 k else 0

theorem read_direct (g : DP.Open R V A) (v : i ∈ V) (w : j ∈ R) :
    readAt A (direct F i) j = A i j := by
  by_cases t : j < i
  · simp [readAt,direct,t]
  simp [readAt,direct,t,g.dag i v j w (le_of_not_gt t)]

theorem read_raw : readAt A (raw a u) = cap u a := by
  funext k;simp [readAt,raw,cap]

abbrev Action (F : Type) := Bool × ℕ × Ref F
def take (F : Type) [Field F] (i : ℕ) : Action F := (false,i,direct F i)
def hold (i : ℕ) (v : Ref F) : Action F := (true,i,v)
def none (F : Type) [Field F] : Ref F := raw (fun _ => 0) 0
theorem none_read : readAt A (none F) = 0 := by ext; simp [none,raw,readAt]

def target (s : ℕ → ℕ) : List (Action F) → ℕ → Ref F
  | [],_ => none F
  | a::l,k => if a.1 && s a.2.1 == k then a.2.2 else target s l k

def marked (s : ℕ → ℕ) : List (Action F) → ℕ → Bool
  | [],_ => false
  | a::l,i => if a.1 then (s a.2.1 != s i) && marked s l i else
      (a.2.1 == i) || marked s l i

def Points (p : Atlas R V A) (l : List (Action F)) (P : Finset ℕ) :=
  ∀ k, ∃ Q, Chain (p.group k).part A (readAt A (target p.key l (p.key k))) Q ∧
    ∀ j ∈ (p.group k).part, j ∈ P ↔ marked p.key l j = true ∨ j ∈ Q

def Describes (p : Atlas R V A) (l : List (Action F)) (S P : Finset ℕ) :=
  P \ V = S ∧ p.Points l P

theorem nil (p : Atlas R V A) (s : Disjoint S V) : p.Describes [] S S := by
  refine ⟨sdiff_eq_self_of_disjoint s,fun k => ⟨∅,.done ?_,?_⟩⟩
  · simp [target,none_read,Vanish]
  intro j hj
  simp [marked,show j ∉ S from fun w => disjoint_left.mp s w ((p.group k).sub hj)]

variable {l : List (Action F)} {w₀ : Ref F}

theorem Describes.pick (e : p.Describes l S P) (v : i ∈ V) :
    p.Describes (take F i :: l) S (insert i P) := by
  refine ⟨?_,?_⟩
  · rw [← e.1]; ext k; simp only [mem_sdiff,mem_insert]; grind
  intro k
  obtain ⟨Q,h,t⟩ := e.2 k
  refine ⟨Q,h,fun j hj => ?_⟩
  simp [marked,t _ hj,take,eq_comm (a:=i) (b:=j),or_assoc]

theorem Describes.reset (e : p.Describes l S P)
    (ch : Chain (p.group i).part A (readAt A w₀) Q) :
    p.Describes (hold i w₀ :: l) S (P \ (p.group i).part ∪ Q) := by
  have sub : Q ⊆ (p.group i).part := by
    generalize readAt A w₀ = a at ch
    induction ch with
    | done => exact empty_subset _
    | step h _ _ _ ih => exact insert_subset h ih
  refine ⟨?_,?_⟩
  · rw [← e.1]; ext k; simp only [mem_sdiff,mem_union]
    have z : k ∈ (p.group i).part → k ∈ V := fun h => (p.group i).sub h
    have u : k ∈ Q → k ∈ (p.group i).part := fun h => sub h
    grind
  intro k
  by_cases r : p.key i = p.key k
  · refine ⟨Q,by rw [← p.same r]; simpa [target,hold,r] using ch,?_⟩
    intro j hj
    have t := (mem_iff.mp hj).2
    have u : j ∈ (p.group i).part := by rwa [p.same r]
    simp [marked,hold,r,t,u]
  obtain ⟨T,h,v⟩ := e.2 k
  refine ⟨T,by simpa [target,hold,r] using h,?_⟩
  intro j hj
  have t := (mem_iff.mp hj).2
  have u : j ∉ (p.group i).part := fun h => r ((mem_iff.mp h).2.symm.trans t)
  have y : j ∉ Q := fun h => u (sub h)
  simp [marked,hold,t,r,v _ hj,u,y]

end Atlas
end NR15.WP
