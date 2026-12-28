import GMP.Time.Search.Requests

/-!
# Path table interface on the concrete ordered search

The program stores precisely the path references it will need to read.
The diagram of a batch says how to construct its commands from old
names. It permits processing newly assigned names in any order.
-/

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI Ordered.Input Names
open scoped symmDiff

variable {n m : ℕ} {x y z : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t w : State (Node n m) Bit} {p : Paths}
  {q : Paths.Queue} {V : ℕ → UMP.Selection m}

def labels (t : State (Node n m) Bit) := Finset.univ.filter (fun x => t.labeled x)

def value (t : State (Node n m) Bit) (x : Node n m) := project (t.path x)

def Image (p : Paths) (t : State (Node n m) Bit) (V : ℕ → UMP.Selection m) :=
  p.Data V (labels t) (value t)

@[simp] theorem mem_labels : x ∈ labels t ↔ t.labeled x = true := by simp [labels]

theorem initial_image :
    Image (Paths.start (m,Tree.capacity n m)).1 (initial A s) (Book.base m) := by
  apply Paths.Data.start
  intro x hx
  have h := mem_labels.mp hx
  simp only [initial,Config.start,decide_eq_true_eq] at h
  have nil : mark x = ∅ := mark_zero (A := A) (s := s) (Reverse.root_side h).2
  simp [value,initial,Config.start,h,project,nil]

theorem Image.read (h : Image p t V) (hx : t.labeled x = true) :
    Paths.ref p.2 (num x) < m + 1 + p.1.gates.size ∧
      V (Paths.ref p.2 (num x)) = project (t.path x) := by
  have bound := Paths.Data.ready h _ (mem_labels.mpr hx)
  rw [Book.next,(Paths.Data.book h).labels] at bound
  exact ⟨bound.trans_le (Nat.add_le_add_left (Paths.Data.book h).space _),
    Paths.Data.value h _ (mem_labels.mpr hx)⟩

theorem Image.hit (h : Image p t V) (hs : Independent A s)
    {k j : ℕ} (hit : (Reverse.execute A s (2*m+n) k).1 = .hit t j x y)
    (lx : t.labeled x = true) (ly : t.labeled y = true) :
    let seeds := #[(Paths.ref p.2 (num x),Paths.ref p.2 (num y))]
    Tape.Valid p.1.gates V ∧ Tape.Ready m p.1.gates seeds ∧
      Tape.result V seeds s = Reverse.project s t x y := by
  obtain ⟨bx,px⟩ := h.read lx
  obtain ⟨by',py⟩ := h.read ly
  refine ⟨(Paths.Data.book h).valid,?_,?_⟩
  · intro i hi
    simp at hi
    obtain rfl : i = 0 := by omega
    exact ⟨bx,by'⟩
  · change s ∆ ((∅ ∆ V (Paths.ref p.2 (num x))) ∆ V (Paths.ref p.2 (num y))) = _
    rw [empty_left,px,py,hit_projection hs hit]

/-- A request uses the old parent even if the new label will point
to a fresh tip after pivot. An input pair is identified by one of
its endpoints. -/
abbrev Plan := Bool × ℕ × ℕ × ℕ × ℕ

namespace Plan

abbrev grow (d : Plan) := d.1
abbrev first (d : Plan) := d.2.1
abbrev second (d : Plan) := d.2.2.1
abbrev tip (d : Plan) := d.2.2.2.1
abbrev anchor (d : Plan) := d.2.2.2.2

def command (d : Plan) (z r : ℕ) :=
  if z = d.tip then Cmd.copy z d.anchor
  else if d.grow then Cmd.pair z d.first ((d.second+1)/2) else Cmd.upper z d.first d.second r

def emit (u : Plan × ℕ × ℕ) : Run Cmd :=
  branch (Cost.eq u.2.1 u.1.tip) (fun _ => ret (Cmd.copy u.2.1 u.1.anchor))
    (fun _ => branch (ret u.1.grow)
      (fun _ => Cost.bind (Cost.add u.1.second 1) fun j =>
        Cost.bind (Cost.div j 2) fun i => ret (Cmd.pair u.2.1 u.1.first i))
      (fun _ => ret (Cmd.upper u.2.1 u.1.first u.1.second u.2.2)))

theorem emit_checked : Expr Bit emit := by
  unfold emit Cmd.copy Cmd.pair Cmd.upper
  certify_cost

theorem emit_spec (d : Plan) (i j : ℕ) :
    (emit (d,i,j)).1 = command d i j ∧ (emit (d,i,j)).2 ≤ 7 := by
  by_cases eq : i = d.tip <;> cases hg : d.grow <;>
    simp [emit,Cost.eq,Cost.add,Cost.div,Cost.bind,ret,branch,command,eq,hg]

end Plan

structure Diagram (t w : State (Node n m) Bit) (d : Plan) : Prop where
  mono : ∀ x, t.labeled x = true → w.labeled x = true
  keep : ∀ x, t.labeled x = true → value w x = value t x
  update : ∀ z, t.labeled z = false → w.labeled z = true →
    Paths.Uses (labels t) (value t) (d.command (num z) (num (t.parent z))) z (value w z)

structure Serial (t w : State (Node n m) Bit) (d : Plan) (q : Paths.Queue) : Prop where
  used : q.1 ≤ q.2.size
  commands : ∀ i < q.1, ∃ z, w.labeled z = true ∧ t.labeled z = false ∧
    Paths.get q i = d.command (num z) (num (t.parent z))
  once : ∀ i j, i < j → j < q.1 → (Paths.get q i).dest ≠ (Paths.get q j).dest
  full : ∀ z, w.labeled z = true → t.labeled z = false →
    ∃ i < q.1, (Paths.get q i).dest = num z

variable {d : Plan}

theorem Diagram.requests (h : Diagram t w d) (order : Serial t w d q) :
    Paths.Requests (labels t) (labels w) (value t) (value w) q := by
  refine ⟨fun x hx => mem_labels.mpr (h.mono x (mem_labels.mp hx)),
    fun x hx => h.keep x (mem_labels.mp hx),order.used,?_,order.once,?_⟩
  · intro i hi
    obtain ⟨z,l,f,e⟩ := order.commands _ hi
    exact ⟨z,mem_labels.mpr l,by simp [f],e.symm ▸ h.update z f l⟩
  · intro z hz ne
    exact order.full z (mem_labels.mp hz) (Bool.eq_false_iff.mpr (mt mem_labels.mpr ne))

theorem Diagram.run (h : Diagram t w d) (order : Serial t w d q) (start : Image p t V) :
    (Paths.run (q,p)).1.1 = q ∧ (Paths.run (q,p)).2 ≤ 1 + 21*q.1 ∧
      ∃ U, Image (Paths.run (q,p)).1.2 w U :=
  Paths.run_spec (h.requests order) start

end GMP.Search.Routes

