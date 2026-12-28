import GMP.Reduction.Array.Build

/-!
# A checked reduction and lifting wrapper

Empty reduced inputs return a fresh all-zero mask. A nonempty call hands
the reduced graph to the supplied routine and lifts its returned mask by
one scalar scatter. The cost theorem charges the reduced routine at its
actual execution, once, and separately bounds all remaining operations.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

abbrev Solver := Input → Run (Array ℕ)

def liftMask (z : Cells) :=
  Cost.bind (size z.1) fun m =>
  Cost.bind (size z.2) fun k =>
  mark m k (isMarked z.2) (pickup z.1)

def noSlots (z : Packed) :=
  Cost.bind (size z.2.2) fun i => Cost.eq i 0

def emptyMask (z : Packed) :=
  Cost.bind (size z.1) fun m => alloc m 0

def finish (p : Solver) (z : Packed) :=
  branch (noSlots z)
    (fun _ => emptyMask z)
    (fun _ => Cost.bind (Cost.frame p z) liftMask)

def wrap (p : Solver) (x : Input) :=
  Cost.bind (compress x) (finish p)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedLift : Checked F liftMask := by
  unfold liftMask
  apply letChecked
  · exact .size (.fst .arg)
  apply letChecked
  · exact .size (.snd (.fst .arg))
  have code := checkedMark (F := F) (n := fun z : (Cells × ℕ) × ℕ => z.1.2)
    (m := fun z => z.2) (.snd (.fst .arg)) (.snd .arg)
    (exprMarked.focus (.snd (.fst (.fst .arg))))
    (exprPickup.focus (.fst (.fst (.fst .arg))))
  exact Checked.output code .snd

theorem checkedNoSlots : Expr F noSlots := by
  unfold noSlots
  apply letExpr
  · exact .size (.snd (.snd .arg))
  exact .idx .eq (.snd .arg) (.lit .index 0)

theorem checkedEmpty : Checked F emptyMask := by
  unfold emptyMask
  apply letChecked
  · exact .size (.fst .arg)
  exact .alloc .index (.snd .arg) (.lit .index 0)

theorem checkedFinish {p : Solver} (h : Checked F p) :
    Checked F (finish p) :=
  .branch checkedNoSlots checkedEmpty (.pipe (.frame h) checkedLift)

theorem checkedWrap {p : Solver} (h : Checked F p) : Checked F (wrap p) :=
  .pipe checkedCompress (checkedFinish h)

def reduce (p : Routine F Input (Array ℕ)) : Routine F Input (Array ℕ) :=
  ⟨wrap p.run,checkedWrap p.checked⟩

end Syntax

variable {n m : ℕ} (G : Instance (Fin n) (Fin m)) {z : Packed} {bits : Array ℕ}

theorem lift_hit (h : Compressed G z) {J : Finset (Fin G.retained.card)}
    (r : Represents J bits) (p : Fin m) :
    Hit (isMarked bits) (pickup z.1) G.retained.card p.val ↔ p ∈ G.pack.lift J := by
  rw [Instance.Packing.lift,Finset.mem_map]
  constructor
  · rintro ⟨i,hi,yes,e⟩
    let q : Fin G.retained.card := ⟨i,hi⟩
    exact ⟨q,(marked_iff r q).mp yes,Fin.ext ((h.label q).symm.trans e)⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.val,q.isLt,(marked_iff r q).mpr hq,h.label q⟩

theorem lift_spec (h : Compressed G z) {J : Finset (Fin G.retained.card)}
    (r : Represents J bits) :
    Represents (G.pack.lift J) (liftMask (z.1,bits)).1 ∧
    (liftMask (z.1,bits)).2 ≤ 7+3*m+9*G.retained.card := by
  obtain ⟨ok,cost⟩ := mark_spec (n := m) (m := G.retained.card)
    (accept := isMarked bits) (address := pickup z.1) (c := 4) (fun _ _ => le_rfl)
  simp only [liftMask,Cost.bind,size,h.size,r.size]
  exact ⟨represents_of_mem ok.size (fun p =>
    (ok.mem _ p.isLt).trans (lift_hit G h r p)),by omega⟩

theorem noSlots_eq (h : Compressed G z) :
    noSlots z = (decide (G.retained.card = 0),3) := by
  simp [noSlots,Cost.bind,size,Cost.eq,h.graph,encode_size]

theorem emptyMask_spec (h : Compressed G z) :
    Represents (∅ : Finset (Fin m)) (emptyMask z).1 ∧ (emptyMask z).2 = 3+3*m := by
  simp only [emptyMask,Cost.bind,size,h.size,alloc]
  exact ⟨represents_of_mem Array.size_replicate (by simp [load_replicate]),by omega⟩

/-- An answer consists of bits corresponding to the original input labels. -/
def Solves (a : Array ℕ) : Prop :=
  ∃ J, Represents J a ∧ G.Maximum J

def subcost (p : Solver) :=
  if G.retained.card = 0 then 0 else (p (encode G.pack.reduced)).2

theorem finish_spec (p : Solver) (h : Compressed G z)
    (ok : 0 < G.retained.card →
      Solves G.pack.reduced (p (encode G.pack.reduced)).1) :
    Solves G (finish p z).1 ∧ (finish p z).2 ≤ 12+12*m+subcost G p := by
  rw [finish,branch,noSlots_eq G h,subcost]
  by_cases he : G.retained.card = 0
  · simp only [he,decide_true,ite_true]
    obtain ⟨rep,cost⟩ := emptyMask_spec G h
    exact ⟨⟨∅,rep,G.empty_maximum he⟩,by omega⟩
  · simp only [he,decide_false,Bool.false_eq_true,ite_false,Cost.frame,h.graph,Cost.bind]
    obtain ⟨J,rep,maximum⟩ := ok (Nat.pos_of_ne_zero he)
    obtain ⟨lifted,cost⟩ := lift_spec G h rep
    exact ⟨⟨G.pack.lift J,lifted,(G.pack.maximum_iff _).mp maximum⟩,
      by have := G.retained_le; omega⟩

/-- A linear overhead for arbitrary multiplicities and for empty instances.
The nonempty branch pays for exactly one execution on the reduced input. -/
theorem wrap_spec (p : Solver)
    (ok : 0 < G.retained.card →
      Solves G.pack.reduced (p (encode G.pack.reduced)).1) :
    Solves G (wrap p (encode G)).1 ∧
      (wrap p (encode G)).2 ≤ 119 + 65*n + 617*m + subcost G p := by
  obtain ⟨reduced,cost⟩ := compress_spec G
  obtain ⟨solved,time⟩ := finish_spec G p reduced ok
  exact bind_bound _ _ _ cost solved time (by omega)

/-- Only positive, polynomially bounded reduced dimensions are needed. -/
theorem reduce_spec {F : Type} [Field F] [DecidableEq F]
    (p : Routine F Input (Array ℕ)) {b : ℕ}
    (ok : ∀ a k, 0 < a → 0 < k → a ≤ n → k ≤ m → a ≤ 4*k → k ≤ a^4 →
      ∀ H : Instance (Fin a) (Fin k),
      Solves H (p.run (encode H)).1 ∧ (p.run (encode H)).2 ≤ b) :
    Solves G ((reduce p).run (encode G)).1 ∧
    ((reduce p).run (encode G)).2 ≤ 119 + 65*n + 617*m + b := by
  have inst := fun (hk : 0 < G.retained.card) =>
    ok _ _ (G.active_pos hk) hk G.active_le G.retained_le
      G.active_le_four G.retained_le_fourth G.pack.reduced
  obtain ⟨good,cost⟩ := wrap_spec G p.run (fun hk => (inst hk).1)
  refine ⟨good,cost.trans (Nat.add_le_add_left ?_ _)⟩
  rw [subcost]
  split
  · exact Nat.zero_le _
  · next hn => exact (inst (Nat.pos_of_ne_zero hn)).2

end GMP.Reduction.ArrayCode
