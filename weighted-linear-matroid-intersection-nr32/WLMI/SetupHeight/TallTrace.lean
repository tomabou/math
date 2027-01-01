import WLMI.SetupHeight.TallConnect

/-! # Composition on the actual recorded events of the wrapper -/
noncomputable section
namespace WLMI.TallBits
open History WeightBits Tall Gauss Twin WLMI.BodyHeight
variable {r n a b m k e : ℕ} (Q : MM.Square) (hn : 0 < n)
  (A B : Tab ℚ r n) (w : Fin n → ℚ)

def charged (k : ℕ) (c : Twin.Tree) (x : V) :=
  ∀ z ∈ (observe c x).events, charge z.1 z.2 ≤ 2^k

theorem charged.mono {c : Twin.Tree} {x : V} (h : charged a c x) (hab : a ≤ b) :
    charged b c x := fun z hz => (h z hz).trans (Nat.pow_le_pow_right (by decide) hab)

theorem charge_seq (c d : Twin.Tree) (x : V) :
    charged k (.seq c d) x ↔ charged k c x ∧ charged k d (out c x) := by
  change (∀ z ∈ ev _ _, _) ↔ _
  rw [ev_seq,List.forall_mem_append]
  rfl

theorem charge_pair (c d : Twin.Tree) (x : V) :
    charged k (.pair c d) x ↔ charged k c x ∧ charged k d x := by
  unfold charged
  rw [pair_events,List.forall_mem_append]

theorem charge_fst (x : V) : charged k (.atom .fst) x := by
  simp [charged,atom_events,charge]

theorem charge_snd (x : V) : charged k (.atom .snd) x := by
  simp [charged,atom_events,charge]

theorem charge_outputs (x : V) :
    charged k (tree (outputsCode (K:=ℚ) (n:=n) r).program) x := by
  intro z hz
  rw [(output_free r n).seen x z hz]
  exact Nat.zero_le _

/-- The reduction and the square solver account for exactly the
nonlinear instructions of the surrounding computation. -/
theorem surround_iff (p : Uniform.Shape) (ξ : p.1.Space) :
    charged k (surround r Q hn p).2 (.prod (inputValue (input A B w)) (p.1.load ξ)) ↔
    charged k (reduction Q hn r) (inputValue (input A B w)) ∧
    charged k p.2 (.prod (inputValue (squareInput Q hn A B w)) (p.1.load ξ)) := by
  change charged k
      (.seq (.pair (.seq (.atom .fst) (reduction Q hn r)) (.atom .snd))
        (.seq p.2 (tree (outputsCode (K:=ℚ) (n:=n) r).program))) _ ↔ _
  rw [charge_seq,charge_pair,charge_seq,charge_seq,out_pair,out_seq,out_atom,out_atom]
  simp only [Instruction.apply,Value.fst,Value.snd,erased_input,charge_fst,charge_snd,
    charge_outputs,and_true,true_and]

/-- A polynomial cap for the square solver, pulled back to the original size. -/
theorem power_bound (hr : n ≤ r) (m e : ℕ) :
    m * (squareBits Q hn A B w)^e ≤ m*24^e * (inputBits A B w)^(3*e) := by
  exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_left (square_bound Q hn A B w hr) e)).trans_eq
    (by rw [mul_pow,←pow_mul,mul_assoc])

theorem surround_charged (hr : n ≤ r) (p : Uniform.Shape) (ξ : p.1.Space)
    (hreduce : charged (a*(inputBits A B w)^b) (reduction Q hn r) (inputValue (input A B w)))
    (hsquare : ∀ (U V : Tab ℚ n n) (f : Fin n → ℚ),
      charged (m*(inputBits U V f)^e) p.2 (.prod (inputValue (input U V f)) (p.1.load ξ))) :
    charged ((a+m*24^e)*(inputBits A B w)^(b+3*e))
      (surround r Q hn p).2 (.prod (inputValue (input A B w)) ((surround r Q hn p).1.load ξ)) := by
  apply (surround_iff Q hn A B w p ξ).mpr
  have hs : 0 < inputBits A B w := by unfold inputBits; omega
  exact ⟨hreduce.mono (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_right hs (Nat.le_add_right ..))),
    (hsquare _ _ w).mono ((power_bound Q hn A B w hr m e).trans
      (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.pow_le_pow_right hs (Nat.le_add_left ..))))⟩

end WLMI.TallBits
end
