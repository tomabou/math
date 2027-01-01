import WLMI.NumberHeight.Digit

/-! # A stride invariant for the entire amplified product -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false
variable {H M S : ℕ}

theorem amplify_safe (L : Laws C) (hn : 0 < N) (hp : 0 < P) (R : ℕ)
    (hh : 0 < H) (he : H ≤ 2^k) (hs : H^d*M ≤ P) (hb : P ≤ 2^k)
    (A : Book K N) (x : V) (ha : ∀ i j l, C.small k (C.code (A i j l))) :
    C.safe k (tree (amplifyCode (K:=K) hn hp R d).program) (block H M (album C A) x) := by
  apply C.seq _ (C.free rfl)
  apply L.fold (fun i w => ∃ S y, w = .prod (.nat S) y ∧ H^i*S ≤ P) (C.free rfl)
  · threadOut C
    exact ⟨M,x,rfl,hs⟩
  intro i hi v hv
  obtain ⟨S,y,rfl,hS⟩ := hv
  have hm := (Nat.le_mul_of_pos_left M (pow_pos hh d)).trans (hs.trans hb)
  have hb' := (Nat.le_mul_of_pos_left S (pow_pos hh (i+1))).trans (hS.trans hb)
  constructor
  · apply C.seq (C.free rfl)
    simp only [countIn,Build.limit]
    threadOut C
    exact one_step L hn hp d R he hm hb' A x _ y ha
  · simp only [countIn,Build.limit]
    threadOut C
    refine ⟨S*H,?_⟩
    have next : H^i*(S*H) ≤ P := by rw [mul_comm S,←mul_assoc,←pow_succ]; exact hS
    exact Exists.imp (fun _ hw => ⟨hw,next⟩) (step_out C hn hp d R H M S A x _ y)

end WLMI.ThreadBits.Indexing
