import GMP.Small.Replay

/-! # Scalar placement and extraction of a contiguous group of registers -/

namespace GMP.Small

open GMP.Cost GMP.Structures.Generation

abbrev Offset := ℕ × Registers

def place (q : Offset × ℕ) : Run (Offset × Bit) :=
  branch (Cost.lt q.2 q.1.1)
    (fun _ => ret (q.1,0))
    (fun _ =>
      Cost.bind (sub q.2 q.1.1) fun i =>
      Cost.bind (Cost.read q.1.2 i 0) fun x => ret (q.1,x))

def pack (q : ℕ × Offset) : Run (Registers × Registers) :=
  let z := fill place 0 q
  ((z.1.1.2,z.1.2),z.2)

def sample (q : Offset × ℕ) : Run (Offset × Bit) :=
  Cost.bind (add q.1.1 q.2) fun i =>
  Cost.bind (Cost.read q.1.2 i 0) fun x => ret (q.1,x)

def extract (q : ℕ × Offset) : Run Registers :=
  let z := fill sample 0 q
  (z.1.2,z.2)

theorem pack_checked : Checked Bit pack := by
  have h : Checked Bit place := by certify_cost
  exact .output (fill_checked .field h 0) (q := fun z : Offset × Registers =>
    (z.1.2,z.2)) (by certify_cost)

theorem extract_checked : Checked Bit extract := by
  have h : Checked Bit sample := by certify_cost
  exact .output (fill_checked .field h 0) .snd

variable {w n : ℕ} {a : Registers} {x : Values} {z : Fin n → Bit}

theorem Bits.pack (h : Bits z a) (w k : ℕ) :
    let r := Small.pack (w,k,a)
    r.1.1 = a ∧ Holds r.1.2 w (inject k z) ∧ r.2 ≤ 3+w*13 := by
  have calls : Calls place (k,a) w (inject k z) 6 := by
    intro i _
    by_cases b : i < k
    · simp [place,branch,Cost.lt,ret,b,inject_zero k z i (.inl b)]
    by_cases top : i-k < n
    · let v : Fin n := ⟨i-k,top⟩
      have a1 : a[i-k]? = some (z v) := h.2 v
      have a2 : inject k z i = z v := by
        have eq : k+v.val = i := Nat.add_sub_of_le (by omega)
        exact eq ▸ inject_at k z v
      simp [place,branch,Cost.lt,ret,b,Cost.bind,sub,Cost.read,a1,a2]
    have a1 := Array.getElem?_eq_none (xs := a) (i := i-k) (by rw [h.1]; omega)
    simp [place,branch,Cost.lt,ret,b,Cost.bind,sub,Cost.read,a1,
      inject_zero k z i (.inr (by omega))]
  obtain ⟨back,ok,cost⟩ := calls.spec 0
  exact ⟨congrArg Prod.snd back,ok,cost⟩

theorem Holds.extract (h : Holds a w x) (k n : ℕ) (fit : k+n ≤ w) :
    let r := Small.extract (n,k,a)
    Bits (fun v : Fin n => x (k+v.val)) r.1 ∧ r.2 ≤ 3+n*11 := by
  have calls : Calls sample (k,a) n (fun i => x (k+i)) 4 := by
    intro i hi
    simp [sample,Cost.bind,add,Cost.read,ret,h.2 (k+i) (by omega)]
  obtain ⟨_,ok,cost⟩ := calls.spec 0
  exact ⟨⟨ok.1,fun i => ok.2 _ i.isLt⟩,cost⟩

end GMP.Small
