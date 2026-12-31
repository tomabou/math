import NR53.ArmJoint

/-! Current capacity, including right after an update. The initial
short side consists of two columns per selected pair and each unit. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
section
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s t : Arena F p r N} {x y z : Vertex p r (N+1)}
  {f : UMP.HI.Fork (Vertex p r (N+1))}

def Allotted (J : Selection p) (S : Selection r) (s : Arena F p r N) : Prop :=
  let c := cfg J S N
  s.vl.Cover s.pool ∧ Pool c.base (c.roots ++ c.input).toFinset s.pool

omit [DecidableEq F] in
theorem allot_rows (M : Three.Data J S F) (sz : 2*J.card+S.card = r) (a : Allotted J S s) :
    (part (cfg J S N).base 0 s.pool).card ≤ r := by
  rw [a.2.size 0]
  exact (initial_parts (s := J) (Z := S) (N := N) (fill M (N+1))).1.trans_eq sz

theorem source (h : workset M N s) : (cfg J S N).ChartSource s :=
  ⟨⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2.1⟩,h.1.2⟩

theorem history (cap : 2*p ≤ N) (h : workset M N s) : (cfg J S N).StageData s := by
  obtain ⟨m,tr⟩ := h.1.1.2.2.2
  exact ((seed (N := N) M).stage (table_support M N)).trace (setup_bank cap) tr

theorem available (cap : 2*p ≤ N) (h : workset M N s) : s.Available := by
  obtain ⟨_,_,j,_,facts,_⟩ := history cap h
  exact facts.active

theorem count_rows (cap : 2*p ≤ N) (sz : 2*J.card+S.card = r) (h : workset M N s)
    (a : Allotted J S s) (m : s.Listed x) (n : s.Listed y) (found : s.fork x y = some f) :
    countIn s f ≤ 4*r :=
  (fork_space (source h) (available cap h) h.2.pool a.1 (listed_label (source h) m).1
    (listed_label (source h) n).1 found).trans (Nat.mul_le_mul_left _ (allot_rows M sz a))

end

/-! Charge small updates to newly labeled vertices. Charge long
column scans only to new active labels on the short side. -/
section
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V]
  {s t : UMP.HI.State V F} {c : Config V} {r n l : ℕ} {b : Bool}

def marked (s : UMP.HI.State V F) := univ.filter fun z => s.labeled z = true

def occupied (c : Config V) (s : UMP.HI.State V F) := by
  classical
  exact univ.filter (fun z => c.base z = true ∧ s.Listed z)

omit [DecidableEq V] in
@[simp] theorem mem_marked (s : UMP.HI.State V F) (x : V) :
    x ∈ marked s ↔ s.labeled x = true := by simp [marked]

omit [DecidableEq V] in
@[simp] theorem mem_occupied (c : Config V) (s : UMP.HI.State V F) (x : V) :
    x ∈ occupied c s ↔ c.base x = true ∧ s.Listed x := by classical simp [occupied]

omit [DecidableEq V] in
theorem occupied_size (c : Config V) (cover : s.vl.Cover s.pool) :
    (occupied c s).card ≤ (part c.base 0 s.pool).card := by
  apply card_le_card
  intro z m
  obtain ⟨g,p,h⟩ := (mem_occupied _ _ _).mp m
  simp [part,g,cover p _ h]

def charge (r n l : ℕ) (b : Bool) := 1 + (r+1)*l + if b then n+1 else 0

def spent (r n : ℕ) (c : Config V) (s : UMP.HI.State V F) :=
  (r+1)*(marked s).card + (n+1)*(occupied c s).card

structure Pays (c : Config V) (s t : UMP.HI.State V F) (l : ℕ) (b : Bool) : Prop where
  labels : (marked s).card + l ≤ (marked t).card
  keep : ∀ x, s.Listed x → t.Listed x
  extra : b = true → ∃ z, c.base z = true ∧ ¬s.Listed z ∧ t.Listed z

omit [DecidableEq V] in
theorem Pays.bound (q : Pays c s t l b) (r n : ℕ) :
    spent r n c s + charge r n l b ≤ spent r n c t + 1 := by
  have sub : occupied c s ⊆ occupied c t := by
    intro x m
    obtain ⟨g,h⟩ := (mem_occupied _ _ _).mp m
    exact (mem_occupied _ _ _).mpr ⟨g,q.keep x h⟩
  have a := Nat.mul_le_mul_left (r+1) q.labels
  rw [Nat.mul_add] at a
  unfold spent charge
  cases b with
  | false =>
    have g := Nat.mul_le_mul_left (n+1) (card_le_card sub)
    simp only [Bool.false_eq_true,ite_false]
    omega
  | true =>
    obtain ⟨z,h,i,j⟩ := q.extra rfl
    have strict : occupied c s ⊂ occupied c t := ⟨sub,fun rev =>
      i ((mem_occupied _ _ _).mp (rev ((mem_occupied _ _ _).mpr ⟨h,j⟩))).2⟩
    have g := Nat.mul_le_mul_left (n+1) (Nat.succ_le_of_lt (card_lt_card strict))
    rw [Nat.mul_succ] at g
    simp only [ite_true]
    omega

theorem pay_list {p : List V} (nd : p.Nodup)
    (old : ∀ x, s.labeled x = true → t.labeled x = true)
    (fresh : ∀ x ∈ p, s.labeled x = false ∧ t.labeled x = true) :
    (marked s).card + p.length ≤ (marked t).card := by
  have dis : Disjoint (marked s) p.toFinset := by
    rw [Finset.disjoint_left]
    intro i m n
    exact Bool.noConfusion (((fresh i (List.mem_toFinset.mp n)).1).symm.trans ((mem_marked _ _).mp m))
  rw [← List.toFinset_card_of_nodup nd,← card_union_of_disjoint dis]
  exact card_le_card (union_subset
    (fun x m => (mem_marked _ _).mpr (old _ ((mem_marked _ _).mp m)))
    (fun x m => (mem_marked _ _).mpr (fresh x (List.mem_toFinset.mp m)).2))

end

end NR53.Ordinary.HI
