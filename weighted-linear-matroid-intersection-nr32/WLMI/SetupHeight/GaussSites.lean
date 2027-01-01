import WLMI.SetupHeight.TallOperations

/-! # Values and nonlinear charges in an ordered elimination -/
noncomputable section
namespace WLMI.GaussBits
open History WeightBits Twin WLMI.BodyHeight WLMI.TallBits Height Gauss
variable {r n m s a t k u : ℕ} {c d : Twin.Tree} {x y z : V}

structure Runs (k : ℕ) (c : Twin.Tree) (x y : V) : Prop where
  check : charged k c x
  value : out c x = y

theorem Runs.seq (h : Runs k c x y) (g : Runs k d y z) : Runs k (.seq c d) x z :=
  ⟨h.check.seq (h.value.symm ▸ g.check),by rw [out_seq,h.value,g.value]⟩

theorem Runs.pair (h : Runs k c x y) (g : Runs k d x z) : Runs k (.pair c d) x (.prod y z) :=
  ⟨h.check.pair g.check,by rw [out_pair,h.value,g.value]⟩

theorem left (x y : V) : Runs k (.atom .fst) (.prod x y) x :=
  ⟨charge_fst _,rfl⟩

theorem right (x y : V) : Runs k (.atom .snd) (.prod x y) y :=
  ⟨charge_snd _,rfl⟩

theorem copy (x : V) : Runs k (.atom .copy) x x :=
  ⟨charged.of_free (fun _ => rfl),rfl⟩

theorem add (X Y : Sq ℚ n) :
    Runs k (tree (addCode (K:=ℚ) (m:=n) (n:=n)).program)
      (.prod (encoded X) (encoded Y)) (encoded (X+Y)) := by
  refine ⟨charged.of_free ?_,build_out addCode (Proofs.WLMI.Gauss.addCode eqQ) (X,Y)⟩
  repeat' first | exact fun _ => rfl | constructor

theorem sub (X Y : Sq ℚ n) :
    Runs k (tree (subCode (K:=ℚ) (m:=n) (n:=n)).program)
      (.prod (encoded X) (encoded Y)) (encoded (X-Y)) := by
  refine ⟨charged.of_free ?_,build_out subCode (Proofs.WLMI.Gauss.subCode eqQ) (X,Y)⟩
  repeat' first | exact fun _ => rfl | constructor

theorem eye (X Y : Sq ℚ n) :
    Runs k (tree (eyeCode (K:=ℚ) (X:=AB ℚ n) (m:=n)).program)
      (.prod (encoded X) (encoded Y)) (encoded (1 : Sq ℚ n)) := by
  refine ⟨charged.of_free ?_,build_out eyeCode
    (Proofs.WLMI.Gauss.eyeCode eqQ (Twin.pair (matLink n n) (matLink n n))) (X,Y)⟩
  repeat' first | exact fun _ => rfl | constructor

theorem crop (A : Sq ℚ (m+m)) (i j : Bool) :
    Runs k (tree (partCode (K:=ℚ) (m:=m) i j).program)
      (encoded A) (encoded (part i j A)) := by
  refine ⟨charged.of_free ?_,build_out _ (Proofs.WLMI.Gauss.partCode eqQ i j) A⟩
  cases i <;> cases j <;> repeat' first | exact fun _ => rfl | constructor

theorem paste (A : Sq ℚ m) (i j : Bool) :
    Runs k (tree (placeCode (K:=ℚ) (m:=m) i j).program)
      (encoded A) (encoded (place i j A)) := by
  refine ⟨charged.of_free ?_,build_out _ (Proofs.WLMI.Gauss.placeCode eqQ i j) A⟩
  cases i <;> cases j <;> repeat' first | exact fun _ => rfl | constructor

theorem resize (A : Mat ℚ m n) (i j : ℕ) :
    Runs k (tree (MM.resizeCode (K:=ℚ) (m:=m) (n:=n) i j).program)
      (encoded A) (encoded (Gauss.resize i j A)) := by
  refine ⟨charged.of_free ?_,build_out _ (Proofs.WLMI.MM.resizeCode eqQ i j) A⟩
  repeat' first | exact fun _ => rfl | constructor

theorem encoded_eq (X : Tab ℚ m n) :
    encoded X = .array (fun i => .array fun j => .field (X i j)) :=
  congrArg Value.array (funext fun i => congrArg Value.array
    (funext fun j => includeScalar_self (X i j)))

theorem singleton (A : Sq ℚ 1) (ha : Table rational A k) :
    Runs k (tree (small (K:=ℚ)).code.program) (encoded A) (encoded (Gauss.scalar A)) := by
  refine ⟨?_,build_out small.code (Proofs.WLMI.Gauss.small eqQ).choose A⟩
  erw [encoded_eq]
  refine charged.table fun _ => charged.table fun _ => charged.seq (charged.of_free ?_) ?_
  · repeat' first | exact fun _ => rfl | constructor
  change charged k (.atom .kinv) _
  unfold charged
  rw [atom_events,List.forall_mem_singleton]
  exact magnitude_le.mpr (((rational_table _).mp ha).reduced 0 0)

end WLMI.GaussBits
end
