import FastLDMI.Blocking.FrozenOrder
import FastLDMI.Blocking.Market
import FastLDMI.HI.Grades

/-!
The frontier after a down-set of shells has been contracted. A tip
survives as long as its own bud has not been contracted. Its pocket
is precisely the latest shell it represents, or a singleton if it
has never served as representative. The pockets and covers below
are proof objects. Runtime data need just one active flag per pair.
-/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

def ExistsCut (F : Frozen T I R K) (C : Finset (V T I R)) :=
  ∃ e ∈ F.cuts, e.1 = C

def ClearAt (P : Finset (Finset (V T I R))) (x : V T I R) :=
  ∀ C ∈ P, x ∉ C

def guardOf : V T I R → V T I R
  | .inr (.inr (.inr r)) => bud r
  | x => x

def Awake (P : Finset (Finset (V T I R))) (x : V T I R) :=
  ClearAt P (guardOf x)

def pocket (P : Finset (Finset (V T I R))) (x : V T I R) :=
  insert x ((P.filter fun C => x ∈ C).biUnion id)

def live (F : Frozen T I R K) (P : Finset (Finset (V T I R))) (t : Finset T)
    (s : Finset I) := by
  classical
  exact (slots t s F.used).filter (Awake P)

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
@[simp] theorem live_mem :
    x ∈ live F P t s ↔ x ∈ slots t s F.used ∧ Awake P x := by classical exact mem_filter

@[simp] theorem pocket_mem :
    x ∈ pocket P y ↔ x = y ∨ ∃ C ∈ P, y ∈ C ∧ x ∈ C := by
  simp only [pocket,mem_insert,mem_biUnion,mem_filter,id_eq,and_assoc]

theorem pocket_self (P : Finset (Finset (V T I R))) (x : V T I R) :
    x ∈ pocket P x := mem_insert_self ..

theorem ClearAt.pocket_eq (h : ClearAt P x) : pocket P x = {x} := by
  ext y
  rw [pocket_mem,mem_singleton]
  exact or_iff_left (by rintro ⟨C,hC,m,_⟩; exact h _ hC m)

theorem ClearAt.insert (h : ClearAt P x) (m : x ∉ H) : ClearAt (insert H P) x := by
  intro C hC
  rcases mem_insert.mp hC with rfl|a
  · exact m
  exact h _ a

theorem awake_insert : Awake (insert H P) x ↔ guardOf x ∉ H ∧ Awake P x := by
  simp [Awake,ClearAt]

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem real_mem : b ∈ realSet H ↔ fst b ∈ H := by simp [realSet,fst]

theorem ExistsCut.branch (h : ExistsCut F C) (v : ∀ e ∈ F.cuts, ProperCut F.used e.1) :
    ∃ a ∈ F.used, splits C a := by
  obtain ⟨e,m,rfl⟩ := h
  obtain ⟨a,u,q,ha,_,w,eq⟩ := v e m
  refine ⟨a,ha,?_⟩
  rw [eq]
  simp [splits,w]

theorem split_eq (h : ProperCut F.used H) (q : splits H a) :
    ∀ x ∈ H, guardOf x ∉ H ↔ x = tip a := by
  obtain ⟨r,e,u,_,_,out,rfl⟩ := h
  have eq : a = r := by
    simp [splits] at q
    simpa [tip] using q.1.resolve_right q.2
  subst r
  rintro (z|((k|m)|(k|m))) hx <;> simp [guardOf,tip,slots,bud] at hx ⊢ <;> grind

theorem proper_bud (h : ProperCut F.used H) (a : R) (u : bud a ∈ H) : tip a ∈ H :=
  Valid.bud_mem h u

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}

def Node (F : Frozen T I R K) (H : Finset (V T I R)) := ExistsCut F H ∨ H = univ

structure Frontier (M : Mat (Axes T I) K) (F : Frozen T I R K) (d : ℕ)
    (P : Finset (Finset (V T I R))) : Prop where
  valid : F.Valid M d
  grade : F.Grades d
  done : ∀ C ∈ P, ExistsCut F C
  order : ∀ C ∈ P, ∀ D, ExistsCut F D → D ⊂ C → D ∈ P

structure Focus (M : Mat (Axes T I) K) (F : Frozen T I R K) (d : ℕ)
    (P : Finset (Finset (V T I R))) (H : Finset (V T I R)) : Prop
    extends Frontier M F d P where
  node : Node F H
  fresh : H ∉ P
  ready : ∀ C, ExistsCut F C → C ⊂ H → C ∈ P

variable {q : Frontier M F d P} {f : Focus M F d P H}

theorem ExistsCut.proper (h : ExistsCut F C) (v : F.Valid M d) : ProperCut F.used C := by
  obtain ⟨e,m,rfl⟩ := h
  exact v.dual.proper e m

theorem ExistsCut.ne (h : ExistsCut F C) (v : F.Valid M d) : C ≠ univ := by
  obtain ⟨a,_,_,u⟩ := h.branch v.dual.proper
  exact fun e => u (e.symm ▸ mem_univ _)

theorem Node.lam (u : Node F C) (v : F.Valid M d) (w : Node F D) :
    C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  rcases u with ⟨e,m,rfl⟩|rfl
  · rcases w with ⟨j,h,rfl⟩|rfl
    · exact v.laminar _ m _ h
    exact .inl (subset_univ _)
  exact .inr (.inl (subset_univ _))

theorem Node.real (u : Node F C) (v : F.Valid M d) (i : I) :
    fst i ∈ C ↔ snd i ∈ C := by
  rcases u with h|rfl
  · exact (h.proper v).real i
  simp

theorem Node.bud_tip (u : Node F C) (v : F.Valid M d) (a : R) :
    bud a ∈ C → tip a ∈ C := by
  rcases u with h|rfl
  · exact proper_bud (h.proper v) _
  simp

theorem Node.includes_guard (u : Node F C) (v : F.Valid M d) (x : V T I R) :
    guardOf x ∈ C → x ∈ C := by
  rcases x with z|((k|m)|(k|m)) <;> first | exact id | exact u.bud_tip v m

theorem Frontier.proper (q : Frontier M F d P) (m : C ∈ P) : ProperCut F.used C :=
  (q.done _ m).proper q.valid

theorem Frontier.lam (q : Frontier M F d P) (m : C ∈ P) (u : D ∈ P) :
    C ⊆ D ∨ D ⊆ C ∨ Disjoint C D :=
  Node.lam (.inl (q.done _ m)) q.valid (.inl (q.done _ u))

theorem Frontier.real (q : Frontier M F d P) (b : I) :
    Awake P (fst b) ↔ Awake P (snd b) := by
  change ClearAt P (fst b) ↔ ClearAt P (snd b)
  exact ⟨fun h C m u => h C m (((q.proper m).real b).mpr u),
    fun h C m u => h C m (((q.proper m).real b).mp u)⟩

theorem Frontier.next (q : Frontier M F d P) (u : Node F H) (n : H ∉ P) (m : C ∈ P) :
    C ⊂ H ∨ Disjoint C H := by
  have e : ¬H ⊆ C := by
    intro h
    by_cases a : C ⊆ H
    · exact n (Subset.antisymm h a ▸ m)
    rcases u with b|rfl
    · exact n (q.order _ m H b ⟨h,a⟩)
    exact a (subset_univ _)
  rcases Node.lam (.inl (q.done _ m)) q.valid u with a|a|a
  · exact .inl ⟨a,e⟩
  · exact False.elim (e a)
  exact .inr a

theorem Focus.advance (f : Focus M F d P H) (h : ExistsCut F H) :
    Frontier M F d (insert H P) where
  valid := f.valid
  grade := f.grade
  done := by simp only [forall_mem_insert]; exact ⟨h,f.done⟩
  order := by
    intro C m D u c
    apply mem_insert_of_mem
    rcases mem_insert.mp m with rfl|a
    · exact f.ready D u c
    exact f.order _ a D u c

theorem Frontier.pocket_side (q : Frontier M F d P) (u : Node F H) (n : H ∉ P)
    (m : i ∈ Regions.pocket P x) : i ∈ H ↔ x ∈ H := by
  rcases pocket_mem.mp m with rfl|⟨C,hC,b,a⟩
  · rfl
  rcases q.next u n hC with w|w
  · exact iff_of_true (w.1 a) (w.1 b)
  exact iff_of_false (disjoint_left.mp w a) (disjoint_left.mp w b)

theorem Focus.inside (f : Focus M F d P H) (m : x ∈ H) : pocket P x ⊆ H :=
  fun _ a => (f.toFrontier.pocket_side f.node f.fresh a).mpr m

theorem Focus.outside (f : Focus M F d P H) (m : x ∉ H) :
    Disjoint (pocket P x) H :=
  disjoint_left.mpr (fun _ a b => m ((f.toFrontier.pocket_side f.node f.fresh a).mp b))

theorem Focus.stays (_f : Focus M F d P H) (m : x ∉ H) : pocket (insert H P) x = pocket P x := by
  ext i
  simp [pocket_mem,m]

theorem Focus.merged (f : Focus M F d P H) (m : x ∈ H) : pocket (insert H P) x = H := by
  ext i
  simp only [pocket_mem,exists_mem_insert,m,true_and]
  have a : i ∈ pocket P x → i ∈ H := fun k => f.inside m k
  simp only [pocket_mem] at a
  exact ⟨fun r => r.elim (fun e => a (.inl e)) (fun e => e.elim id (fun h => a (.inr h))),fun r => .inr (.inl r)⟩

theorem Focus.split_awake (f : Focus M F d P H) (u : splits H a) : Awake P (tip a) := by
  intro C m h
  have inC := proper_bud (f.proper m) a h
  rcases f.toFrontier.next f.node f.fresh m with c|c
  · exact u.2 (c.1 h)
  exact disjoint_left.mp c inC u.1

theorem Focus.live_step (f : Focus M F d P H) (h : ExistsCut F H) (u : splits H a) :
    live F (insert H P) t s = replaceBlock (live F P t s) H (tip a) := by
  have w : a ∈ F.used := by
    obtain ⟨j,m,r⟩ := h.branch f.valid.dual.proper
    have eq := (split_eq (h.proper f.valid) r _ u.1).mp u.2
    simp [tip] at eq
    exact eq.symm ▸ m
  ext x
  simp only [live_mem,awake_insert,replaceBlock,mem_insert,mem_sdiff]
  by_cases m : x ∈ H
  · rw [split_eq (h.proper f.valid) u _ m]
    have q := f.split_awake u
    have k : tip a ∈ slots t s F.used := mem_tip.mpr w
    grind
  have g : guardOf x ∉ H := fun q => m (f.node.includes_guard f.valid _ q)
  have n : x ≠ tip a := ne_of_mem_of_not_mem u.1 m |>.symm
  tauto

end
end FastLDMI.Blocking.Regions
