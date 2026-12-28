import GMP.Time.Search.LedgerCut

/-!
# Correspondence between numeric links and exposed tokens

At an actual registration, all inspected member names were block
names in the old directory. Future creation slots stay clear.
-/

namespace GMP.Search.Cuts.Book

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input GMP.Search.Union Change

variable {n m k : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {xs : List (Node n m)} {live : Node n m → Bool} {lev : Node n m → ℕ}
  {f : Family (Node n m)} {q : Book} {r : Roll.Data}

theorem outline_iff (h : q.Stores f) (xs : List (Node n m)) (b : Node n m)
    (p : Token (Node n m)) :
    Links.outline q.ports xs b (slot p) ↔ f.Hit b xs p := by
  unfold Links.outline Links.includes Family.Hit Family.At
  have top (z) : elt q.ports (num z) = address (f.port z) := h.top z
  simp only [ne_eq,slot_at,top,address_eq]

def attach (q : Book) (b : ℕ) (r : Roll.Data) :=
  Links.attach ((b,r),(q.dim+q.count,q.ports),q.links)

structure Attached (q : Book) (g : Family (Node n m)) (r : Roll.Data)
    (u : Run (Roll.Data × Links.Work)) : Prop where
  hold : u.1.1 = r ∧ u.1.2.1 = (q.dim+q.count,q.ports)
  size : u.1.2.2.size = q.links.size
  parents : ∀ p, g.active p → elt u.1.2.2 (slot p) = wallId n m (g.parent p)
  rest : ∀ i, g.size ≤ i → i < Tree.capacity n m → elt u.1.2.2 (Tree.capacity n m+i) = 0

theorem future (h : q.Holds t f) (u : Transfer t w b xs) (i : ℕ) (hi : f.size ≤ i) :
    ¬ Links.outline q.ports xs b (Tree.capacity n m + i) := by
  intro marked
  have hit := (outline_iff h.stores xs b (.wall i)).mp marked
  have prior : i < f.size := (Family.from_hit h.sound u hit).1
  exact hi.not_gt prior

theorem attach_spec (h : q.Holds t f) (u : Transfer t w b xs)
    (e : r = Roll.encode lev live xs) (v : Wall (Node n m)) :
    let a := q.attach (num b) r
    Attached q (f.add b xs v) r a ∧ a.2 = 13+9*xs.length := by
  subst r
  let N := Tree.capacity n m
  let g := f.add b xs v
  obtain ⟨keep,same,size,cost,lookup⟩ :=
    Links.attach_spec (lev := lev) (live := live) (xs := xs) b (q.dim+q.count) q.ports q.links
  have far (i) (h0 : f.size ≤ i) (h1 : i < N) :
      elt (q.attach (num b) (Roll.encode lev live xs)).1.2.2 (N+i) = 0 := by
    have lt := bound b
    have ne : N+i ≠ num b := by unfold N at *; omega
    have inRange : N+i < q.links.size := by rw [h.stores.lsize]; unfold N at *; omega
    exact (lookup (N+i) inRange).trans (by
      rw [ite_eq_right ne,ite_eq_right (future h u i h0)]
      exact h.stores.rest _ h0 h1)
  refine ⟨⟨⟨keep,same⟩,size,?_,fun i hi hi' => far i (Nat.le_of_succ_le hi) hi'⟩,cost⟩
  intro p on
  rcases Family.active_out on with old|rfl
  · have lt : slot p < q.links.size := h.stores.lsize.symm ▸ slot_limit h.bound old
    refine (lookup _ lt).trans ?_
    by_cases z : p = .raw b
    · subst p
      have no : ¬ f.Hit b xs (.raw b) := fun h => h.1 rfl
      rw [ite_eq_left (slot_raw b),Family.parents_out (p := .raw b) True.intro no,
        h.sound.seed _ u.seed]
      rfl
    rw [ite_eq_right (mt (slot_at p b).mp z)]
    by_cases hit : f.Hit b xs p
    · rw [ite_eq_left ((outline_iff h.stores xs b p).mpr hit),
        Family.parents_hit old hit,h.stores.dimension,h.stores.length]
      rfl
    rw [ite_eq_right ((outline_iff h.stores xs b p).not.mpr hit),Family.parents_out old hit]
    exact h.stores.parents _ old
  rw [Family.new_parent]
  exact far f.size le_rfl h.bound

end GMP.Search.Cuts.Book
