import FastLDMI.Audit.BlockFrame.Frames

/-! Addresses appear in call order. A present cell contributes one pair of cache indices. The absent-pair path contributes the empty list. -/

namespace FastLDMI.Audit.BlockFrame
open LDMI DTree Arbor Tier
open scoped Matrix
noncomputable section

variable {T I U V W K A : Type}

variable [Field K] [DecidableEq U] [DecidableEq W]
  (B : Matrix (Axes T I) (Axes T I) K)

def rowAddresses (p : Kernel T I U W) (v : Index W) (i : U) :=
  v.list.flatMap (fun j => (request p i j).address.toList)

def addresses (a : Index U) (p : Kernel T I U W) (v : Index W) :=
  a.list.flatMap (rowAddresses p v)

omit [DecidableEq U] in
theorem row_accesses (p : Kernel T I U W) (v : Index W) (i : U) :
    (row B p v i).accesses = rowAddresses p v i := by
  have h := scan_accesses 0 (fun j => cell B (request p i j)) v
  simp only [cell_accesses] at h
  rw [rowAddresses,← h]
  simp only [row,cells,Run.accesses,List.filterMap_append,openRow]
  split <;> simp only [List.filterMap_cons,Step.address,List.filterMap_nil,
    List.nil_append,List.append_nil]

theorem table_accesses (a : Index U) (p : Kernel T I U W) (v : Index W) :
    (table B a p v).out.accesses = addresses a p v := by
  simp only [table,scan_accesses,row_accesses,addresses]

theorem blocks_accesses (a : Index U) (v : Index W)
    (e : Kernel T I U U) (r : Kernel T I U W) :
    (blocks B a v e r).accesses = addresses a e a ++ addresses a r v := by
  rw [← table_accesses B,← table_accesses B]
  simp only [blocks,Run.accesses,List.filterMap_append,List.filterMap_cons,
    Step.address,List.filterMap_nil,List.nil_append,List.append_nil]

omit [DecidableEq U] [DecidableEq W] in
theorem mapped (a : Index U) (p : Kernel T I U W) (v : Index W)
    (f : U → W → Axes T I × Axes T I)
    (h : ∀ i j, (request p i j).address = some (f i j)) :
    addresses a p v = a.list.flatMap (fun i => v.list.map (f i)) := by
  have z : rowAddresses p v = fun i => v.list.map (f i) := by
    funext i
    unfold rowAddresses
    induction v.list with
    | nil => rfl
    | cons j l ih => rw [List.flatMap_cons,h,ih]; rfl
  rw [addresses,z]

variable [DecidableEq T] [DecidableEq I]

theorem absent (v : Index (Axes T I)) : (root v B none).accesses = [] := by
  simp [root,blocks_accesses,addresses,rowAddresses,request,Request.address]

theorem present (v : Index (Axes T I)) (a b : T) :
    let f := fun i => (Sum.inl (Root.names a b i) : Axes T I)
    (root v B (some (a,b))).accesses =
      Index.bools.list.flatMap (fun i => Index.bools.list.map (fun j => (f i,f j))) ++
      Index.bools.list.flatMap (fun i => v.list.map (fun j => (f i,j))) := by
  rw [root,blocks_accesses]
  exact congrArg₂ (· ++ ·) (mapped _ _ _ _ (fun _ _ => rfl))
    (mapped _ _ _ _ (fun _ _ => rfl))

theorem terminals (v : Index (Axes T I)) (s : Finset T) (a : Index s) :
    let f := Maximum.atTerminal I s
    (maximum v B s a).accesses =
      a.list.flatMap (fun i => a.list.map (fun j => (f i,f j))) ++
      a.list.flatMap (fun i => v.list.map (fun j => (f i,j))) := by
  rw [maximum,blocks_accesses]
  exact congrArg₂ (· ++ ·) (mapped _ _ _ _ (fun _ _ => rfl))
    (mapped _ _ _ _ (fun _ _ => rfl))

end
end FastLDMI.Audit.BlockFrame
