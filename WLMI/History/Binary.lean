import WLMI.History.Bounds

/-!
# Binary lengths of scalars observed during setup and execution

The lists count events. Array and stack arguments are shared values.
The summed estimate applies to any choice of one numeric leaf per event,
so it does not count a recursively expanded copy of a shared array.
-/
noncomputable section
namespace WLMI.History
open WeightBits Twin Setup
variable {r n b k t : ℕ} {x y : V}

private theorem exponent (a : ℕ) : a ≤ 2^(a.log2+1) := by
  by_cases ha : a = 0
  · exact ha ▸ Nat.zero_le _
  · exact ((Nat.log2_lt ha).mp (Nat.lt_succ_self _)).le

private theorem log_bound {a : ℕ} (h : a ≤ 2^b) : a.log2 ≤ b := by
  by_cases ha : a = 0
  · simp [ha]
  · apply Nat.le_of_lt_succ
    apply (Nat.log2_lt ha).mpr
    rw [pow_succ]
    have := Nat.two_pow_pos b
    omega

def peak (l : List ℕ) : ℕ := l.foldr max 0

theorem peak_le {l : List ℕ} : peak l ≤ k ↔ ∀ v ∈ l, v ≤ k := by
  induction l with
  | nil => simp [peak]
  | cons a l ih =>
    change max a (peak l) ≤ k ↔ _
    rw [max_le_iff, ih]
    simp

/-- Setup literals, the smaller operand of each multiplication, and
each inversion argument. Zero is used for all other instructions. -/
def nonlinear (p : Compiler) (x : Input ℚ r n) (ξ : Tape p r n) : ℕ :=
  peak (((SetupBits.history p (r,n)).map SetupBits.Tick.small) ++
    (body p x ξ).events.map (fun e => charge e.1 e.2))

theorem charges_iff (p : Compiler) (x : Input ℚ r n) (ξ : Tape p r n) :
    Charges p x ξ k ↔ nonlinear p x ξ ≤ 2^k := by
  rw [nonlinear,peak_le]
  constructor
  · intro h v hv
    rcases List.mem_append.mp hv with hg | he
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      exact h.gen a ha
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      exact h.exec a ha
  · intro h
    exact ⟨fun a ha => h _ (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)),
      fun e he => h _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩))⟩

def localBits (p : Compiler) (x : Input ℚ r n) (ξ : Tape p r n) :=
  (nonlinear p x ξ).log2+1

theorem actual_charges (p : Compiler) (x : Input ℚ r n) (ξ : Tape p r n) :
    Charges p x ξ (localBits p x ξ) :=
  (charges_iff p x ξ).mpr (exponent _)

def scalarBits : V → ℕ
  | .field q => bits q + 1
  | .real w => 2*((costReal w).log2+1)+1
  | .int a => a.natAbs.log2+2
  | .nat a => a.log2+1
  | .bit _ => 1
  | _ => 0

theorem Fits.width (h : Fits b x) (hi : Inside y x) : scalarBits y ≤ 2*b+3 := by
  cases y <;> simp only [scalarBits] <;> try omega
  case field q =>
    have a := log_bound (h.scalar hi).1
    have d := log_bound (h.scalar hi).2
    unfold bits
    omega
  case real w =>
    obtain ⟨q,rfl,hq⟩ := h.weight hi
    rw [costReal_cast]
    have := log_bound (magnitude_le.mpr hq)
    omega
  case int => have := log_bound (h.integer hi); omega
  case nat => have := log_bound (h.natural hi); omega

def Selects (l : List Event) (f : Event → V) :=
  ∀ e ∈ l, Inside (f e) e.2 ∨ Inside (f e) (e.1.apply e.2)

def summed (p : Compiler) (x : Input ℚ r n) (ξ : Tape p r n) (f : Event → V) :=
  ((SetupBits.history p (r,n)).map fun a => a.peak.log2+1).sum +
  ((body p x ξ).events.map fun e => scalarBits (f e)).sum

private theorem sum_le {X : Type} {l : List X} {f : X → ℕ}
    (h : ∀ a ∈ l, f a ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
      (h _ (List.mem_cons_self ..))

theorem Short.total {p : Compiler} {X : Input ℚ r n} {ξ : Tape p r n}
    (h : Short p X ξ b) {f : Event → V} (hf : Selects (body p X ξ).events f) :
    summed p X ξ f ≤ (run p X ξ).2 * (2*b+3) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (record_count p X ξ))
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · apply sum_le
    intro a ha
    have := log_bound (h.setup a ha)
    omega
  · apply sum_le
    intro e he
    rcases hf e he with hi|hi
    · exact (h.trace.1 e he).1.width hi
    · exact (h.trace.1 e he).2.width hi

/-- Unconditional reduction to a single local quantity measured on
the actual run. The conclusion is uniform over all finite compilers. -/
theorem actual (p : Compiler) (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n) :
    let X := input A B w
    let t := (run p X ξ).2
    let h := bound (inputBits A B w) t (localBits p X ξ)
    (SetupBits.history p (r,n)).length + (body p X ξ).events.length ≤ t ∧
    Short p X ξ h ∧
    ∀ f, Selects (body p X ξ).events f → summed p X ξ f ≤ t*(2*h+3) := by
  have hs := trace_bound p A B w ξ (actual_charges ..) (le_refl _)
  exact ⟨record_count .., hs, fun _ hf => hs.total hf⟩

end WLMI.History
