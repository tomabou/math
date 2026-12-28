import GMP.Time.Search.Four

/-!
# Checked four-site corrections in the path dictionary

The second candidate can coincide with the retiring entrance. It may
also fail the membership test. The order of the four writes enforces
the simultaneous assignment in these exceptional cases too.
-/

namespace GMP.Search.Probe

open GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Reverse Ordered.Input Names

abbrev Plan := ℕ × ℕ × ℕ × ℕ × ℕ × Bool

namespace Plan

abbrev bud (d : Plan) := d.1
abbrev tip (d : Plan) := d.2.1
abbrev g (d : Plan) := d.2.2.1
abbrev b (d : Plan) := d.2.2.2.1
abbrev c (d : Plan) := d.2.2.2.2.1
abbrev inner (d : Plan) := d.2.2.2.2.2

end Plan

def shift (z : Plan × Witness) : Run Bool :=
  Cost.bind (Cost.eq z.1.b z.1.g) fun same =>
  Cost.bind (Cost.neg same) fun different =>
  Cost.bind (Cost.conj different z.1.inner) fun eligible =>
  Cost.bind (lookup (z.2,z.1.b,z.1.c)) fun contact =>
  Cost.bind (Cost.isZero contact) fun zero =>
  Cost.bind (Cost.neg zero) fun seen =>
  Cost.conj eligible seen

theorem shift_checked : Expr Bit shift := by certify_cost [lookup_checked]

theorem shift_cost (d : Plan) (a : Rows) (p : Codes) : (shift (d,a,p)).2 ≤ 176 := by
  have := lookup_cost a p d.b d.c
  simp only [shift,Cost.bind,Cost.eq,Cost.neg,Cost.isZero,Cost.conj]
  omega

/-- Retain the old retiring unit and compute both candidate indices
before a single buffer update occurs. -/
def operands (z : Plan × Witness) : Run (Pair × Pair) :=
  Cost.bind (Cost.read z.2.2 z.1.g (0,0)) fun g =>
  Cost.bind (Cost.read z.2.2 z.1.b (0,0)) fun b =>
  branch (shift z) (fun _ => ret (g,b.1,g.1)) (fun _ => ret (g,b))

theorem operands_checked : Expr Bit operands := by certify_cost [shift_checked]

theorem operands_cost (d : Plan) (a : Rows) (p : Codes) :
    (operands (d,a,p)).2 ≤ 181 := by
  have := shift_cost d a p
  simp only [operands,Cost.bind,Cost.read,branch,ret]
  split <;> dsimp only <;> omega

abbrev Edits := ((Plan × Pair × Pair) × Rows) × Codes

def edits (z : Edits) : Run Edits :=
  Cost.bind (edit z z.1.1.1.b z.1.1.2.2) fun v =>
  Cost.bind (edit v v.1.1.1.g (0,0)) fun w =>
  Cost.bind (edit w w.1.1.1.tip (0,0)) fun u =>
  edit u u.1.1.1.bud u.1.1.2.1

theorem edits_checked : Checked Bit edits := by certify_cost

def patch (z : Plan × Witness) : Run Witness :=
  Cost.bind (operands z) fun uv =>
  Cost.bind (edits (((z.1,uv),z.2.1),z.2.2)) fun w =>
  ret (w.1.2,w.2)

theorem patch_checked : Checked Bit patch := by certify_cost [operands_checked,edits_checked]

theorem patch_cost (d : Plan) (a : Rows) (p : Codes) :
    (patch (d,a,p)).2 ≤ 190 := by
  have := operands_cost d a p
  change (operands (d,a,p)).2 + (7 + 0 + 1) + 1 ≤ 190
  omega

theorem patch_rows (d : Plan) (a : Rows) (p : Codes) : (patch (d,a,p)).1.1 = a := rfl

theorem patch_size (d : Plan) (a : Rows) (p : Codes) : (patch (d,a,p)).1.2.size = p.size := by
  simp only [patch,Cost.bind,edits,edit,Cost.write,ret,Array.size_setIfInBounds]

theorem code_write (p : Codes) (i : ℕ) (q : Pair) (j : ℕ) (hj : j < p.size) :
    code (p.setIfInBounds i q) j = if j = i then q else code p j := by
  by_cases h : j = i
  · subst i
    simp [code,hj]
  simp [code,h,Ne.symm h]

theorem patch_code (d : Plan) (a : Rows) (p : Codes) (j : ℕ) (hj : j < p.size) :
    code (patch (d,a,p)).1.2 j =
      if j = d.bud then code p d.g
      else if j = d.tip ∨ j = d.g then (0,0)
      else if j = d.b ∧ (shift (d,a,p)).1 then ((code p d.b).1,(code p d.g).1)
      else code p j := by
  simp only [patch,Cost.bind,edits,edit,Cost.write,ret]
  rw [code_write _ _ _ _ (by simpa),
      code_write _ _ _ _ (by simpa),
      code_write _ _ _ _ (by simpa),
      code_write _ _ _ _ hj]
  unfold operands
  simp only [Cost.bind,Cost.read,branch,ret,code]
  split_ifs <;> grind

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {a : Rows} (T : Tree.Chart G s a) (hs : Independent G.matrix s)
  {p : Codes} {u : Node n m → Physical.Code (Node n m)}

def plan (d : Step2 (Node n m)) (b : Node n m) : Plan :=
  (num d.bud,num d.tip,num d.g,num b,num d.c,d.inside b)

include T hs in
theorem shift_val (h : Stores p u) (d : Step2 (Node n m)) (b : Node n m) :
    (shift (plan d b,a,p)).1 = Physical.shift d (chartAt G.matrix s (2*m+n)) u b := by
  simp only [shift,Cost.bind,Cost.eq,Cost.neg,Cost.conj,Cost.isZero,plan,Plan.b,Plan.c,
    Plan.g,Plan.inner,lookup_val T hs h,Physical.shift]
  apply Bool.eq_iff_iff.mpr
  simp [Names.injective.eq_iff]

include T hs in
theorem patch_stores (h : Stores p u) (d : Step2 (Node n m)) (b : Node n m) :
    Stores (patch (plan d b,a,p)).1.2 (Physical.patch d (chartAt G.matrix s (2*m+n)) u b) where
  size := (patch_size _ _ _).trans h.size
  reads x := by
    rw [patch_code _ _ _ _ (h.size.symm ▸ bound x),shift_val T hs h]
    simp only [plan,Plan.bud,Plan.tip,Plan.g,Plan.b,Names.injective.eq_iff,h.reads,
      Physical.patch]
    split_ifs <;> rfl

end GMP.Search.Probe

