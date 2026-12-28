import GMP.Time.Search.Pigment

/-!
# Exact reduction of the physical contact graph

The search enrolls records from its current code array, and original
targets via unit codes. Both are interpreted in the same tree.
A numerical contact in the correct orientation is exactly the bit
of the reference two-unit dictionary, without any block hypothesis.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit Ordered.Input

variable {c : Store} {a : Probe.Rows} {n m H : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {p : Probe.Codes}
  {u v : Physical.Code (Ordered.Input.Node n m)} {x y : Ordered.Input.Node n m}

def coords (c : Store) (a : Probe.Rows) (u : Physical.Code (Ordered.Input.Node n m)) :=
  (geometry ((c,a),Probe.encode u)).1

def Base (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (x : Ordered.Input.Node n m) (u : Physical.Code (Ordered.Input.Node n m)) :=
  ∀ v, Physical.Uses u v → (config G.matrix s).base v = (config G.matrix s).base x

theorem Base.original (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (x : Ordered.Input.Node n m) : Base G s x (Physical.unit x) := by
  intro v h
  rw [Physical.uses_unit] at h
  subst v; rfl

theorem Base.side (h : Base G s x u) (T : Tree.Chart G s a)
    (l : Prepared n a c H) (hn : 0 < n) :
    Side c n ((config G.matrix s).base x) (coords c a u) :=
  ⟨symbol_side T l hn (fun e h₀ => h e (.inl h₀)),symbol_side T l hn (fun e h₀ => h e (.inr h₀))⟩

theorem coords_spec (T : Tree.Chart G s a) (l : Prepared n a c H) (hn : 0 < n)
    (hs : UMP.Independent G.matrix s) (u v : Physical.Code (Ordered.Input.Node n m)) :
    Physical.value (UMP.HI.Reverse.chartAt G.matrix s (2*m+n)) u v =
      contact c (points (coords c a u)) (brush (coords c a v)) +
      contact c (points (coords c a v)) (brush (coords c a u)) := by
  rw [← Probe.contact_val T hs]
  simp only [Probe.contact,combine_val,fadd,Probe.probe_val,Intervals.symmetric,coords,
    (geometry_eq _ _ _).1,contact,wash,points,brush,direct T l hn]
  ac_rfl

theorem exact_contact (T : Tree.Chart G s a) (l : Prepared n a c H) (hn : 0 < n)
    (hs : UMP.Independent G.matrix s) (b : Base G s x u) (d : Base G s y v) :
    Physical.value (UMP.HI.Reverse.chartAt G.matrix s (2*m+n)) u v ≠ 0 ↔
    ((config G.matrix s).base x = true ∧ (config G.matrix s).base y = false ∧
      contact c (points (coords c a u)) (brush (coords c a v)) ≠ 0) ∨
    ((config G.matrix s).base y = true ∧ (config G.matrix s).base x = false ∧
      contact c (points (coords c a v)) (brush (coords c a u)) ≠ 0) := by
  rw [coords_spec T l hn hs]
  exact directed l (b.side T l hn) (d.side T l hn)

abbrev Environment := ((ℕ × ℕ) × Store) × Probe.Rows
abbrev Signed := Bool × Term

def unpack (z : Environment × ℕ × Probe.Pair) : Run Signed :=
  Cost.bind (Frozen.side ((z.1.1.1,z.1.2),z.2.1)) fun b =>
  Cost.bind (geometry ((z.1.1.2,z.1.2),z.2.2)) fun t =>
  ret (b,t)

def fromOriginal (z : Environment × ℕ) : Run Signed := unpack (z.1,z.2,z.2,0)
def fromCurrent (z : (Environment × Probe.Codes) × ℕ) : Run Signed :=
  Cost.bind (Cost.read z.1.2 z.2 (0,0)) fun p => unpack (z.1.1,z.2,p)

theorem unpack_checked : Expr Bit unpack := by
  certify_cost [Frozen.side_checked,geometry_checked]

theorem fromOriginal_checked : Expr Bit fromOriginal := by certify_cost [unpack_checked]
theorem fromCurrent_checked : Expr Bit fromCurrent := by certify_cost [unpack_checked]

theorem unpack_spec (T : Tree.Chart G s a) (c : Store) (x : Ordered.Input.Node n m)
    (u : Physical.Code (Ordered.Input.Node n m)) :
    let z := unpack ((((n,m),c),a),Names.num x,Probe.encode u)
    z.1 = ((config G.matrix s).base x,coords c a u) ∧ z.2 ≤ 43 := by
  have side := Frozen.side_eq n m a (Names.num x)
  have read := (geometry_eq c a (Probe.encode u)).2
  simp only [unpack,Cost.bind,ret,side.1,Frozen.part_eq T,coords]
  exact ⟨trivial,by have := side.2; omega⟩

theorem original_spec (T : Tree.Chart G s a) (c : Store) (x : Ordered.Input.Node n m) :
    let z := fromOriginal ((((n,m),c),a),Names.num x)
    z.1 = ((config G.matrix s).base x,coords c a (Physical.unit x)) ∧ z.2 ≤ 43 :=
  unpack_spec T c x (Physical.unit x)

theorem current_spec {f : Ordered.Input.Node n m → Physical.Code (Ordered.Input.Node n m)}
    (T : Tree.Chart G s a) (h : Probe.Stores p f) (c : Store) (x : Ordered.Input.Node n m) :
    let z := fromCurrent (((((n,m),c),a),p),Names.num x)
    z.1 = ((config G.matrix s).base x,coords c a (f x)) ∧ z.2 ≤ 45 := by
  have z := unpack_spec T c x (f x)
  have eq := h.reads x
  unfold Probe.code at eq
  simp only [fromCurrent,Cost.bind,Cost.read,eq]
  exact ⟨z.1,by have := z.2; omega⟩

end GMP.Search.Geometry
