import Rank2.Large.Order
import Rank2.Large.RequestTable

/-! Materialise all requested rows and registers once per epoch before
the bank roll. The individual membership checks use no field arithmetic. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial.Request
open PutMask Run Finset Code Flow
variable {m k a d s q c : ℕ} {I J C U B K : Type} {W : Wire}
  [Fintype I] [Online.Address I] [DecidableEq I] [Fintype B] [Online.Address B] [DecidableEq B]
  [Field K] [DecidableEq K] {h : K → ℕ} {x : W K}
  {v : View m I J C U}

abbrev LineSets (m : ℕ) (I : Type) := Finset (Line m) × Finset (AddrSet (Line m) I)

def decode (m : ℕ) (I : Type) [Fintype I] [Online.Address I] [DecidableEq I] :
    Flow (Bitmap m I) (Bitmap m I) (LineSets m I) :=
  (extractSet .fst).bind fun R => (extractSet .snd).map (R,·)

def reading (m : ℕ) (I : Type) [Fintype I] :=
  Fintype.card (Line m)*4+Fintype.card (AddrSet (Line m) I)*4

omit [Fintype B] [DecidableEq B] in
theorem decode_ok (R : Finset (Line m)) (S : Finset (AddrSet (Line m) I)) (h : K → ℕ) :
    Holds (decode m I) h (PutMask.bits R,PutMask.bits S) (PutMask.bits R,PutMask.bits S)
      (R,S) (reading m I) 0 := by
  let x := (PutMask.bits R,PutMask.bits S)
  have hr : Meets ((Code.fst : Code (Bitmap m I) _).run h x) (PutMask.bits R) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hs : Meets ((Code.snd : Code (Bitmap m I) _).run h x) (PutMask.bits S) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact Holds.bind (extractSet_ok hr) ((extractSet_ok hs).map (R,·))

def one (b : Batches m B k) (v : View m I J C U) (j : B) : Flow W W (LineSets m I) :=
  (decode m I).runOn ((prepare (b.block j) v).seq (compute v.p))

omit [Fintype B] [DecidableEq B] [Online.Address B] in
theorem one_ok (hp : v.p.Valid a) (b : Batches m B k) (j : B) (h : K → ℕ) (x : W K) :
    Holds (one b v j) h x x (b.right v.p v.site j,b.registry v.p v.site j)
      (cost m (Fintype.card I) a+reading m I) 0 :=
  (decode_ok _ _ _).runOn (compute_ok hp b j h x)

variable [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] {P : Program d m s q c I J C U B}

def readAll (P : Program d m s q c I J C U B) (v : View m I J C U) :
    Flow W W (Request m I B) :=
  (Flow.everyAll (one P.batches v) (fun _ => (∅,∅))).map
    (fun f => ⟨fun j => (f j).1,fun j => (f j).2⟩)

def total (P : Program d m s q c I J C U B) :=
  Fintype.card B*(P.kernels.N*(Fintype.card C*8+52)+1)

omit [DecidableEq K] [DecidableEq B] [DecidableEq I] [Online.Address I] [Online.Address B] [Online.Address J] [Online.Address C] [Online.Address U] in
theorem price (hf : P.Fits) :
    Fintype.card B*(cost m (Fintype.card I) (Fintype.card C)+reading m I+1) ≤ total P := by
  have hl := hf.labels
  have hr := hf.rows
  have hs := hf.data
  have hm : m ≤ P.kernels.N := by rw [line_size] at hl; omega
  unfold total cost reading
  refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)
  rw [show Fintype.card (Line m)+(Fintype.card I+Fintype.card (Line m)) =
      Fintype.card (AddrSet (Line m) I) by simp [AddrSet]]
  have hc := Nat.mul_le_mul_right (Fintype.card C*4+13) hl
  have hd := Nat.mul_le_mul_right (Fintype.card C*4+13) hs
  simp only [Nat.mul_add,← Nat.mul_assoc] at hc hd ⊢
  omega

omit [Online.Address J] [Online.Address C] [Online.Address U] in
theorem readAll_ok (hf : P.Fits) (hp : v.p.Valid (Fintype.card C)) (h : K → ℕ) (x : W K) :
    Holds (readAll P v) h x x (request P v) (total P) 0 := by
  let r := fun j => (P.batches.right v.p v.site j,P.batches.registry v.p v.site j)
  obtain ⟨t,ht,he⟩ := Flow.everyAll_spec (P := fun j a => a = r j)
    (fun j => ⟨_,rfl,one_ok hp P.batches j h x⟩) (fun _ => (∅,∅))
  rw [funext ht] at he
  exact (he.map (fun f => Request.mk (fun j => (f j).1)
    (fun j => (f j).2))).weaken (price hf) le_rfl

end Rank2.Large.Trial.Request
