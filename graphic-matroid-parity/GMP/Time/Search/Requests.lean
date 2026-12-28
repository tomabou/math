import GMP.Time.Search.Paths

/-!
# Valid projection commands and batches

A command uses only references present before the current batch.
Therefore gate numbering can follow any serial emission order within a
batch, including one different from the scan slot order.
-/

namespace GMP.Search.Routes.Paths

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI Ordered.Input Names
open scoped symmDiff

variable {n m : ℕ} {S D : Finset (Node n m)} {L R : Node n m → UMP.Selection m}
  {p : Paths} {V : ℕ → UMP.Selection m} {e : Cmd} {x y z r : Node n m}

theorem Uses.extend {w : UMP.Selection m}
    (h : Uses S L e z w) (sub : S ⊆ D) (eq : ∀ x ∈ S, R x = L x) :
    Uses D R e z w where
  dest := h.dest
  valid := fun _ _ _ _ hd sup hit => h.valid hd (sub.trans sup) (fun x hx => (hit _ (sub hx)).trans (eq x hx))

theorem Uses.copy (hx : x ∈ S) :
    Uses S L (Cmd.copy (num z) (num x)) z (L x) := by
  refine ⟨rfl,?_⟩
  intro p V D R h sub eq
  have ready := h.ready x (sub hx)
  simp only [args,Cmd.copy,Cmd.left,Cmd.right,Cmd.via,Cmd.leaf,ite_true,h.null,
    Tape.earlier,Tape.combine,h.value x (sub hx),eq x hx,h.book.valid.empty,empty_right]
  exact ⟨⟨ready,by omega,by omega⟩,trivial⟩

theorem Uses.pair (hx : x ∈ S) (i : Fin m) :
    Uses S L (Cmd.pair (num z) (num x) (i.val+1)) z (L x ∆ {i}) := by
  refine ⟨rfl,?_⟩
  intro p V D R h sub eq
  have ready := h.ready x (sub hx)
  simp only [args,Cmd.pair,Cmd.left,Cmd.right,Cmd.via,Cmd.leaf,ite_true,h.null,
    Tape.earlier,Tape.combine,h.value x (sub hx),eq x hx,h.book.valid.empty,empty_right,
    h.book.valid.label]
  have nr : i.val+1 < p.1.next := by unfold Book.next; rw [h.book.labels]; omega
  exact ⟨⟨ready,nr,by omega⟩,trivial⟩

theorem Uses.upper (hx : x ∈ S) (hy : y ∈ S) (hr : r ∈ S) :
    Uses S L (Cmd.upper (num z) (num x) (num y) (num r)) z
      ((L x ∆ L y) ∆ L r) := by
  refine ⟨rfl,?_⟩
  intro p V D R h sub eq
  simp only [args,Cmd.upper,Cmd.left,Cmd.right,Cmd.via,Cmd.leaf,(positive y).ne',ite_false,
    Tape.earlier,Tape.combine,h.value x (sub hx),eq x hx,h.value y (sub hy),eq y hy,
    h.value r (sub hr),eq r hr]
  exact ⟨⟨h.ready _ (sub hx),h.ready _ (sub hy),h.ready _ (sub hr)⟩,trivial⟩

theorem Data.rename (h : Data p V S L) (eq : ∀ x ∈ S, R x = L x) :
    Data p V S R := {h with value := fun x hx => (h.value _ hx).trans (eq x hx).symm}

theorem Data.issue (h : Data p V D R) (sub : S ⊆ D) (eq : ∀ x ∈ S, R x = L x)
    (fresh : z ∉ D) (good : Uses S L e z (R z)) :
    Data (Paths.issue (p,e)).1 (p.1.push V (args p.2 e)) (insert z D) R := by
  rw [issue_val]
  have a := h.install fresh (good.extend sub eq)
  simpa using a

abbrev Queue := ℕ × Array Cmd

def get (q : Queue) (i : ℕ) : Cmd := q.2[i]?.getD (0,0,0,0,0)

def step (i : ℕ) (z : Queue × Paths) : Run (Queue × Paths) :=
  Cost.bind (Cost.read z.1.2 i (0,0,0,0,0)) fun e =>
  Cost.frame issue (z.1,z.2,e)

def run (z : Queue × Paths) : Run (Queue × Paths) := Cost.loop z.1.1 step z

theorem run_checked : Checked Bit run := by certify_cost [issue_checked]

theorem step_val (q : Queue) (p : Paths) (i : ℕ) :
    (step i (q,p)).1 = (q,(issue (p,get q i)).1) := rfl

theorem step_cost (q : Queue) (p : Paths) (i : ℕ) :
    (step i (q,p)).2 ≤ 19 := by
  change 1 + (issue (p,get q i)).2 + 1 ≤ 19
  have := issue_cost p (get q i)
  omega

variable {q : Queue}

structure Requests (S D : Finset (Node n m)) (L R : Node n m → UMP.Selection m)
    (q : Queue) : Prop where
  mono : S ⊆ D
  keep : ∀ x ∈ S, R x = L x
  used : q.1 ≤ q.2.size
  good : ∀ i < q.1, ∃ z ∈ D, z ∉ S ∧ Uses S L (get q i) z (R z)
  once : ∀ i j, i < j → j < q.1 → (get q i).dest ≠ (get q j).dest
  full : ∀ z ∈ D, z ∉ S → ∃ i < q.1, (get q i).dest = num z

def through (S : Finset (Node n m)) (q : Queue) (k : ℕ) :=
  S ∪ Finset.univ.filter (fun z => ∃ i < k, (get q i).dest = num z)

theorem mem_through {k : ℕ} :
    z ∈ through S q k ↔ z ∈ S ∨ ∃ i < k, (get q i).dest = num z := by
  simp [through]

theorem Requests.done (h : Requests S D L R q) : through S q q.1 = D := by
  ext z
  rw [mem_through]
  constructor
  · rintro (old|⟨i,hi,e⟩)
    · exact h.mono old
    obtain ⟨u,hu,_,ok⟩ := h.good i hi
    exact (Names.injective (e.symm.trans ok.dest)).symm ▸ hu
  intro hz
  by_cases old : z ∈ S
  · exact .inl old
  exact .inr (h.full z hz old)

theorem through_succ {k : ℕ} (e : (get q k).dest = num z) :
    through S q (k+1) = insert z (through S q k) := by
  ext x
  simp only [mem_through,Finset.mem_insert]
  constructor
  · rintro (hx|⟨i,hi,out⟩)
    · exact .inr (.inl hx)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with before|eq
    · exact .inr (.inr ⟨i,before,out⟩)
    subst i
    exact .inl (Names.injective (out.symm.trans e))
  rintro (rfl|hx|⟨i,hi,out⟩)
  · exact .inr ⟨k,by omega,e⟩
  · exact .inl hx
  exact .inr ⟨i,by omega,out⟩

theorem Requests.before (h : Requests S D L R q) (initial : Data p V S L) (k : ℕ)
    (hk : k ≤ q.1) :
    let u := Cost.loop k step (q,p)
    u.1.1 = q ∧ u.2 ≤ 1 + 21*k ∧
      ∃ U, Data u.1.2 U (through S q k) R := by
  induction k with
  | zero =>
    have first : through S q 0 = S := by ext; simp [mem_through]
    exact ⟨rfl,Nat.le_refl _,V,first.symm ▸ initial.rename h.keep⟩
  | succ k ih =>
    obtain ⟨same,cost,U,cur⟩ := ih (by omega)
    let w := (Cost.loop k step (q,p)).1.2
    have valid : Data w U (through S q k) R := cur
    obtain ⟨z,_,fresh,good⟩ := h.good k hk
    have sub : S ⊆ through S q k := Finset.subset_union_left
    have new : z ∉ through S q k := by
      intro old
      obtain ⟨j,hj,e⟩ := (mem_through.mp old).resolve_left fresh
      exact h.once j k hj hk (e.trans good.dest.symm)
    have next := valid.issue sub h.keep new good
    rw [Cost.loop_succ]
    have state : (Cost.loop k step (q,p)).1 = (q,w) := Prod.ext same rfl
    dsimp only
    rw [state,step_val,through_succ good.dest]
    refine ⟨rfl,?_,_,next⟩
    have := step_cost q w k
    omega

theorem run_spec (h : Requests S D L R q) (initial : Data p V S L) :
    (run (q,p)).1.1 = q ∧ (run (q,p)).2 ≤ 1 + 21*q.1 ∧
      ∃ U, Data (run (q,p)).1.2 U D R := by
  have out := h.before initial q.1 le_rfl
  rw [h.done] at out
  exact out

end GMP.Search.Routes.Paths

