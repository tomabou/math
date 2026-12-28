import Init

section
/-
Binary scaling for a commuting determinant, at coefficient level.
Lean 4.28.0, core library only.

The input list represents the nonzero coefficients AFTER collecting equal
commuting monomials.  A row records an unchanged monomial and coefficient,
together with an integer t-exponent.  Theorems below describe the actual
truncated updates, which do not consult the input list again.  They do not
claim that materializing this list is polynomial-time.  The executable algorithm
implements the same transformations by sparse reconstruction.
-/

namespace WScaling

/-- Dimension n is the number of variables, including any auxiliary labels. -/
abbrev Power (n : Nat) := Fin n → Nat
abbrev Weight (n : Nat) := Fin n → Int

structure Term (n : Nat) (K : Type) where
  key : Power n
  coeff : K

abbrev Support (n : Nat) (K : Type) := List (Term n K)
abbrev Row (n : Nat) (K : Type) := Term n K × Int

structure State (n : Nat) (K : Type) where
  mu : Int
  prec : Int
  rows : List (Row n K)

variable {n : Nat} {K : Type}

/-- Signed dot product, restricted to a list of coordinates. -/
def dotAt (u : Weight n) (x : Power n) : List (Fin n) → Int
  | [] => 0
  | i :: is => u i * (x i : Int) + dotAt u x is

def dot (u : Weight n) (x : Power n) : Int :=
  dotAt u x (List.finRange n)

def change (u : Weight n) (i : Fin n) (e : Int) : Weight n :=
  fun j => if j = i then u j + e else u j

theorem unique_coords (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
      intro i h
      have : i.val + 1 = 0 := congrArg Fin.val h
      omega
    · rw [List.Nodup, List.pairwise_map]
      exact ih.imp (by intros; simp_all)

theorem dotAt_congr (u v : Weight n) (x : Power n) (is : List (Fin n))
    (h : ∀ i ∈ is, u i = v i) : dotAt u x is = dotAt v x is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [dotAt, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem dot_change (u : Weight n) (x : Power n) (i : Fin n) (e : Int) :
    dot (change u i e) x = dot u x + e * (x i : Int) := by
  unfold dot
  generalize h : List.finRange n = is
  have hn : is.Nodup := h ▸ unique_coords n
  have hm : i ∈ is := h ▸ List.mem_finRange i
  clear h
  induction is with
  | nil => simp at hm
  | cons j is ih =>
    obtain ⟨hj, hs⟩ := List.nodup_cons.mp hn
    by_cases hji : j = i
    · subst j
      have ht : dotAt (change u i e) x is = dotAt u x is := by
        apply dotAt_congr
        intro k hk
        have hki : k ≠ i := by intro he; exact hj (he ▸ hk)
        simp [change, hki]
      simp only [dotAt, ht]
      simp only [change, ↓reduceIte, Int.add_mul]
      omega
    · have hi := (List.mem_cons.mp hm).resolve_left (Ne.symm hji)
      simp only [dotAt, ih hs hi]
      simp only [change, if_neg hji]
      omega

theorem dot_scale (c : Int) (u : Weight n) (x : Power n) :
    dot (fun i => c * u i) x = c * dot u x := by
  unfold dot
  generalize List.finRange n = is
  induction is with
  | nil => simp [dotAt]
  | cons i is ih => simp [dotAt, ih, Int.mul_add, Int.mul_assoc]

theorem dot_neg (u : Weight n) (x : Power n) :
    dot (fun i => -u i) x = -dot u x := by
  simpa using dot_scale (-1) u x

theorem dot_zero (x : Power n) : dot (fun _ => 0) x = 0 := by
  simpa using dot_scale 0 (fun _ => (0 : Int)) x

/-- A degree bound is only imposed on labels that really occur. -/
def Bounded (f : Support n K) (d : Int) : Prop :=
  ∀ a ∈ f, ∀ i, (a.key i : Int) ≤ d

/-- A finite minimum with a witness.  In particular f cannot be empty. -/
def IsMin (f : Support n K) (u : Weight n) (mu : Int) : Prop :=
  (∀ a ∈ f, mu ≤ dot u a.key) ∧ ∃ a ∈ f, dot u a.key = mu

/-- Complete normalized coefficient list below a precision cutoff. -/
def table (f : Support n K) (u : Weight n) (mu P : Int) : List (Row n K) :=
  (f.filter (fun a => decide (dot u a.key - mu < P))).map
    (fun a => (a, dot u a.key - mu))

def Valid (f : Support n K) (u : Weight n) (s : State n K) : Prop :=
  IsMin f u s.mu ∧ s.rows = table f u s.mu s.prec

theorem mem_table {f : Support n K} {u : Weight n} {mu P : Int} {a : Term n K} {j : Int} :
    (a, j) ∈ table f u mu P ↔ a ∈ f ∧ j = dot u a.key - mu ∧ j < P := by
  simp only [table, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨b, ⟨hb, hp⟩, rfl, rfl⟩
    exact ⟨hb, rfl, hp⟩
  · rintro ⟨hb, rfl, hp⟩
    exact ⟨a, ⟨hb, hp⟩, rfl, rfl⟩

theorem Valid.mem {f : Support n K} {u : Weight n} {s : State n K}
    (hs : Valid f u s) {a : Term n K} {j : Int} :
    (a, j) ∈ s.rows ↔ a ∈ f ∧ j = dot u a.key - s.mu ∧ j < s.prec := by
  rw [hs.2, mem_table]

/-- Initialization at zero weights, with every support term in degree zero. -/
def initial (P : Int) (f : Support n K) : State n K :=
  ⟨0, P, f.map (fun a => (a, 0))⟩

theorem initial_valid {P : Int} {f : Support n K} (hp : 0 < P) (hf : f ≠ []) :
    Valid f (fun _ => 0) (initial P f) := by
  constructor
  · cases f with
    | nil => contradiction
    | cons a t =>
      exact ⟨fun b _ => by simp [initial, dot_zero], a, by simp, dot_zero a.key⟩
  · simp [initial, table, dot_zero, hp]
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]

/-- Substitute t² for t.  No new coefficient information is used. -/
def double (s : State n K) : State n K :=
  ⟨2 * s.mu, 2 * s.prec, s.rows.map (fun r => (r.1, 2 * r.2))⟩

theorem double_valid {f : Support n K} {u : Weight n} {s : State n K}
    (hs : Valid f u s) : Valid f (fun i => 2 * u i) (double s) := by
  constructor
  · constructor
    · intro a ha
      have := hs.1.1 a ha
      simp only [double, dot_scale]
      omega
    · obtain ⟨a, ha, he⟩ := hs.1.2
      exact ⟨a, ha, by simp only [double, dot_scale, he]⟩
  · simp only [double, hs.2, table, List.map_map, Function.comp_def, dot_scale,
      Int.mul_sub]
    have he : (fun a : Term n K => decide (dot u a.key - s.mu < s.prec)) =
        (fun a : Term n K => decide (2 * dot u a.key - 2 * s.mu < 2 * s.prec)) := by
      funext a
      exact decide_eq_decide.mpr (by omega)
    rw [he]

/-- A decrease of precision is just a filter. -/
def trim (P : Int) (s : State n K) : State n K :=
  ⟨s.mu, P, s.rows.filter (fun r => decide (r.2 < P))⟩

theorem trim_valid {f : Support n K} {u : Weight n} {s : State n K} {P : Int}
    (hs : Valid f u s) (hp : P ≤ s.prec) : Valid f u (trim P s) := by
  refine ⟨hs.1, ?_⟩
  simp only [trim, hs.2, table, List.filter_map, List.filter_filter, Function.comp_def]
  congr 2
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

end WScaling

end

section
/-
A signed one-coordinate correction, including exact recovery of a from a
truncated coefficient list and exactness at every retained exponent.
-/

namespace WScaling

variable {n : Nat} {K : Type} {d e : Int}
variable {f : Support n K} {u : Weight n} {s : State n K}

/-- The integral offset for negative corrections. -/
def offset (d e : Int) : Int := if e < 0 then d else 0

def jump (d e : Int) (x : Nat) : Int := offset d e + e * x

theorem jump_bounds {x : Nat} (hx : (x : Int) ≤ d) (he : -1 ≤ e ∧ e ≤ 1) :
    0 ≤ jump d e x ∧ jump d e x ≤ d := by
  have cases : e = -1 ∨ e = 0 ∨ e = 1 := by omega
  rcases cases with rfl | rfl | rfl <;> simp [jump, offset] <;> omega

/-- Visible rows of L, before reducing its absolute t-order. -/
def shifted (d : Int) (i : Fin n) (e : Int) (s : State n K) : List (Row n K) :=
  s.rows.map (fun r => (r.1, r.2 + jump d e (r.1.key i)))

/-- Minimum of a list of times, using a sentinel when the list is empty. -/
def floorWith (cap : Int) : List (Row n K) → Int
  | [] => cap
  | r :: t => if r.2 < floorWith cap t then r.2 else floorWith cap t

theorem floorWith_le {cap : Int} {r : Row n K} {t : List (Row n K)} (h : r ∈ t) :
    floorWith cap t ≤ r.2 := by
  induction t with
  | nil => simp at h
  | cons a t ih =>
    rw [floorWith]
    rcases List.mem_cons.mp h with rfl | hm
    · split <;> omega
    · have := ih hm
      split <;> omega

theorem floorWith_attained {cap : Int} {t : List (Row n K)} (h : floorWith cap t < cap) :
    ∃ a, (a, floorWith cap t) ∈ t := by
  induction t with
  | nil => simp [floorWith] at h
  | cons a t ih =>
    rw [floorWith] at h ⊢
    split at h
    next ha =>
      rw [if_pos ha]
      exact ⟨a.1, List.mem_cons_self⟩
    next ha =>
      rw [if_neg ha]
      obtain ⟨b, hb⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb⟩

def loss (d : Int) (i : Fin n) (e : Int) (s : State n K) : Int :=
  floorWith (d + 1) (shifted d i e s)

/-- An algorithm using just the current table.  Missing rows never have to be
reconstructed: a nonnegative jump takes all of them outside the cutoff. -/
def step (d : Int) (i : Fin n) (e : Int) (s : State n K) : State n K :=
  let a := loss d i e s
  ⟨s.mu - offset d e + a, s.prec - a,
   ((shifted d i e s).filter (fun r => decide (r.2 < s.prec))).map
     (fun r => (r.1, r.2 - a))⟩

theorem mem_shifted (hs : Valid f u s) {i : Fin n} {x : Term n K} {j : Int} :
    (x, j) ∈ shifted d i e s ↔
    x ∈ f ∧ j = dot u x.key - s.mu + jump d e (x.key i) ∧ dot u x.key - s.mu < s.prec := by
  simp only [shifted, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨y, k, hk, rfl, rfl⟩
    obtain ⟨hy, he, hp⟩ := hs.mem.mp hk
    exact ⟨hy, by omega, by omega⟩
  · rintro ⟨hx, rfl, hp⟩
    exact ⟨x, dot u x.key - s.mu, hs.mem.mpr ⟨hx, rfl, hp⟩, rfl, rfl⟩

theorem loss_upper (i : Fin n) (hs : Valid f u s) (hb : Bounded f d)
    (he : -1 ≤ e ∧ e ≤ 1) (hp : d < s.prec) : loss d i e s ≤ d := by
  obtain ⟨x, hx, hz⟩ := hs.1.2
  have hj := jump_bounds (hb x hx i) he
  have hm : (x, jump d e (x.key i)) ∈ shifted d i e s :=
    (mem_shifted hs).mpr ⟨hx, by omega, by omega⟩
  exact Int.le_trans (floorWith_le (cap := d+1) hm) hj.2

/-- The minimum obtained on visible rows is the exact minimum on ALL terms. -/
theorem exact_loss (i : Fin n) (hs : Valid f u s) (hb : Bounded f d)
    (he : -1 ≤ e ∧ e ≤ 1) (hp : d < s.prec) :
    (∀ x ∈ f, loss d i e s ≤ dot u x.key - s.mu + jump d e (x.key i)) ∧
    ∃ x ∈ f, loss d i e s = dot u x.key - s.mu + jump d e (x.key i) := by
  have ha := loss_upper i hs hb he hp
  constructor
  · intro x hx
    by_cases h : dot u x.key - s.mu < s.prec
    · have hm : (x, dot u x.key - s.mu + jump d e (x.key i)) ∈ shifted d i e s :=
        (mem_shifted hs).mpr ⟨hx, rfl, h⟩
      exact floorWith_le hm
    · have hj := jump_bounds (hb x hx i) he
      omega
  · have ha' : loss d i e s < d + 1 := by omega
    obtain ⟨x, hx⟩ := floorWith_attained ha'
    obtain ⟨hm, hv, _⟩ := (mem_shifted hs).mp hx
    exact ⟨x, hm, hv⟩

theorem loss_bounds (i : Fin n) (hs : Valid f u s) (hb : Bounded f d)
    (he : -1 ≤ e ∧ e ≤ 1) (hp : d < s.prec) :
    0 ≤ loss d i e s ∧ loss d i e s ≤ d := by
  obtain ⟨x, hx, hv⟩ := (exact_loss i hs hb he hp).2
  have hj := jump_bounds (hb x hx i) he
  have hz := hs.1.1 x hx
  exact ⟨by omega, loss_upper i hs hb he hp⟩

/-- Formula (1), including the witness for the new minimum. -/
theorem step_min (i : Fin n) (hs : Valid f u s) (hb : Bounded f d)
    (he : -1 ≤ e ∧ e ≤ 1) (hp : d < s.prec) :
    IsMin f (change u i e) (s.mu - offset d e + loss d i e s) := by
  obtain ⟨hl, x, hx, hv⟩ := exact_loss i hs hb he hp
  constructor
  · intro y hy
    have := hl y hy
    unfold jump at this
    rw [dot_change]
    omega
  · refine ⟨x, hx, ?_⟩
    unfold jump at hv
    rw [dot_change]
    omega

/-- Full coefficientwise equality mod t^(P-a), not just a bound on exponents. -/
theorem step_valid (i : Fin n) (hs : Valid f u s) (hb : Bounded f d)
    (he : -1 ≤ e ∧ e ≤ 1) (hp : d < s.prec) :
    Valid f (change u i e) (step d i e s) := by
  refine ⟨step_min i hs hb he hp, ?_⟩
  simp only [step, shifted, hs.2, table, List.map_map, List.filter_map,
    List.filter_filter, Function.comp_def, dot_change, jump]
  congr 1
  · funext a
    change (a, _) = (a, _)
    congr 1
    omega
  · apply List.filter_congr
    intro x hx
    have hn := (jump_bounds (hb x hx i) he).1
    unfold jump at hn
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem step_precision (i : Fin n) (hs : Valid f u s) (hb : Bounded f d)
    (he : -1 ≤ e ∧ e ≤ 1) (hp : d < s.prec) :
    s.prec - d ≤ (step d i e s).prec ∧ (step d i e s).prec ≤ s.prec := by
  have := loss_bounds i hs hb he hp
  simp only [step]
  omega

end WScaling

end

section
/-
Precise precision accounting along a whole signed binary expansion.
The executable run function only reads f in its zero-weight initial state.
-/

namespace WScaling

variable {n : Nat} {K : Type} {d : Int}
variable {f : Support n K} {u : Weight n} {s : State n K}

def digit (v : Int) : Int :=
  if v < 0 then -(↑(v.natAbs % 2) : Int) else ↑(v.natAbs % 2)

theorem digit_bounds (v : Int) : -1 ≤ digit v ∧ digit v ≤ 1 := by
  unfold digit
  split <;> omega

def budget (n : Nat) (d : Int) : Int := n * d + 1

theorem budget_pos (n : Nat) (hd : 0 ≤ d) : 0 < budget n d := by
  have := Int.mul_nonneg (Int.natCast_nonneg n) hd
  unfold budget
  omega

/-- The genuine algorithm acts on the state.  sweepWeights is its specification. -/
def sweep (d : Int) (v : Weight n) : List (Fin n) → State n K → State n K
  | [], s => s
  | i :: is, s => sweep d v is (step d i (v i) s)

def sweepWeights (v : Weight n) : List (Fin n) → Weight n → Weight n
  | [], u => u
  | i :: is, u => sweepWeights v is (change u i (v i))

theorem sweepWeights_eq (v : Weight n) (is : List (Fin n)) (hn : is.Nodup)
    (u : Weight n) (j : Fin n) :
    sweepWeights v is u j = if j ∈ is then u j + v j else u j := by
  induction is generalizing u with
  | nil => simp [sweepWeights]
  | cons i is ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hn
    rw [sweepWeights, ih ht]
    by_cases hj : j = i
    · subst j
      simp [hi, change]
    · simp [change, hj]

/-- Every intermediate precision satisfies the advertised cutoff. -/
def Safe (d : Int) (v : Weight n) (N hi : Int) : List (Fin n) → State n K → Prop
  | [], s => N ≤ s.prec ∧ s.prec ≤ hi
  | i :: is, s =>
      d < s.prec ∧ N ≤ s.prec ∧ s.prec ≤ hi ∧ Safe d v N hi is (step d i (v i) s)

theorem sweep_valid (v : Weight n) (is : List (Fin n)) {N hi : Int}
    (hd : 0 ≤ d) (hb : Bounded f d) (hv : ∀ i, -1 ≤ v i ∧ v i ≤ 1)
    (hN : 0 < N) (hs : Valid f u s)
    (hp : N + (is.length : Int) * d ≤ s.prec) (hhi : s.prec ≤ hi) :
    Valid f (sweepWeights v is u) (sweep d v is s) ∧
    N ≤ (sweep d v is s).prec ∧ (sweep d v is s).prec ≤ hi ∧
    Safe d v N hi is s := by
  induction is generalizing u s with
  | nil =>
    simp only [List.length_nil, Int.ofNat_zero, Int.zero_mul, Int.add_zero] at hp
    exact ⟨hs, hp, hhi, hp, hhi⟩
  | cons i is ih =>
    simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul,
      Int.one_mul] at hp
    have hx := Int.mul_nonneg (Int.natCast_nonneg is.length) hd
    have hpd : d < s.prec := by omega
    have hstep := step_valid i hs hb (hv i) hpd
    have hbds := step_precision i hs hb (hv i) hpd
    obtain ⟨hval, hlo, hhi', hsafe⟩ := ih hstep (by omega) (by omega)
    exact ⟨hval, hlo, hhi', hpd, by omega, hhi, hsafe⟩

/-- Double, sweep, then discard excess precision.  The coordinate list also
includes zero digits; their step is proved to be the identity below. -/
def roundStep (d : Int) (v : Weight n) (s : State n K) : State n K :=
  trim (budget n d) (sweep d v (List.finRange n) (double s))

theorem round_valid (v : Weight n) (hd : 0 ≤ d) (hb : Bounded f d)
    (hv : ∀ i, -1 ≤ v i ∧ v i ≤ 1) (hs : Valid f u s) (hp : s.prec = budget n d) :
    Valid f (fun i => 2 * u i + v i) (roundStep d v s) ∧
    (roundStep d v s).prec = budget n d ∧
    Safe d v (budget n d + 1) (2 * budget n d) (List.finRange n) (double s) := by
  have hn := budget_pos n hd
  have hx : budget n d + 1 + ((List.finRange n).length : Int) * d ≤ (double s).prec := by
    simp only [List.length_finRange, double, hp, budget]
    omega
  obtain ⟨hval, hlo, _, hsafe⟩ := sweep_valid v (List.finRange n) (hi := 2 * budget n d)
    hd hb hv (by omega) (double_valid hs) hx (by simp [double, hp])
  have he : sweepWeights v (List.finRange n) (fun i => 2 * u i) =
      (fun i => 2 * u i + v i) := by
    funext i
    rw [sweepWeights_eq v _ (unique_coords n)]
    simp
  rw [he] at hval
  exact ⟨trim_valid hval (by omega), rfl, hsafe⟩

end WScaling

end

section
/-
The degree and the leading face, including the empty-support case.
Each coefficient stays attached to its exponent vector throughout the run.
-/

namespace WScaling

variable {n : Nat} {K : Type} {d : Int}
variable {f : Support n K} {w : Weight n}

def maxAt (w : Weight n) : List (Fin n) → Nat
  | [] => 0
  | i :: is => max (w i).natAbs (maxAt w is)

def norm (w : Weight n) : Nat := maxAt w (List.finRange n)

theorem le_maxAt {i : Fin n} {is : List (Fin n)} (h : i ∈ is) (w : Weight n) :
    (w i).natAbs ≤ maxAt w is := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rw [maxAt]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem le_norm (w : Weight n) (i : Fin n) : (w i).natAbs ≤ norm w :=
  le_maxAt (List.mem_finRange i) w

structure Result (n : Nat) (K : Type) where
  degree : Int
  face : Support n K

def Correct (f : Support n K) (w : Weight n) (r : Result n K) : Prop :=
  (∀ x ∈ f, dot w x.key ≤ r.degree) ∧
  r.face ≠ [] ∧
  r.face = f.filter (fun x => decide (dot w x.key = r.degree))

theorem Correct.mem {r : Result n K} {x : Term n K} (hr : Correct f w r) :
    x ∈ r.face ↔ x ∈ f ∧ dot w x.key = r.degree := by
  simp only [hr.2.2, List.mem_filter, decide_eq_true_eq]

theorem Correct.witness {r : Result n K} (hr : Correct f w r) :
    ∃ x ∈ f, dot w x.key = r.degree := by
  have h := hr.2.1
  cases ht : r.face with
  | nil => contradiction
  | cons x xs =>
    exact ⟨x, hr.mem.mp (by rw [ht]; exact List.mem_cons_self)⟩

/-- Nonzero support means that zero is impossible at a reported coefficient. -/
def Reduced [Zero K] (f : Support n K) : Prop :=
  f.Pairwise (fun a b => a.key ≠ b.key) ∧ ∀ a ∈ f, a.coeff ≠ 0

end WScaling

end

section
/-
Mixed signed objective and unsigned radix tie-break. Coordinates are zero-based.
The first coordinate has the largest place value. Euclidean quotients work
unchanged at negative optima.
-/

namespace WScaling

variable {n : Nat} {K : Type} {d B : Int}
variable {f : Support n K} {w : Weight n} {x y : Power n}

theorem pow_positive (hB : 0 < B) (k : Nat) : 0 < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_pos ih hB

end WScaling

end

section
/-
Decoding a single monomial and its nonzero coefficient from the final answer.
The only field law used to evaluate the isolated leading face is c+0=c.
-/

namespace WScaling

variable {n : Nat} {K : Type} {d B : Int}
variable {f : Support n K} {w : Weight n} {x : Power n}

structure Witness (n : Nat) (K : Type) where
  degree : Int
  winner : Term n K

def Optimal [Zero K] (f : Support n K) (w : Weight n) (a : Witness n K) : Prop :=
  a.winner ∈ f ∧ a.winner.coeff ≠ 0 ∧ dot w a.winner.key = a.degree ∧
  ∀ x ∈ f, dot w x.key ≤ a.degree

end WScaling

end

section
/-
The sign guarantee for Frank–Tardos weight reduction. The charged construction
is proved in Compression.Weights and Compression.Reduction.
-/

namespace WScaling

variable {n : Nat} {K : Type} {d N : Int}
variable {f : Support n K} {w v : Weight n} {x y : Power n}

def massAt (x : Power n) : List (Fin n) → Int
  | [] => 0
  | i :: is => (x i : Int) + massAt x is

def mass (x : Power n) : Int := massAt x (List.finRange n)

def TotalBound (f : Support n K) (N : Int) : Prop :=
  ∀ a ∈ f, mass a.key ≤ N

def delta (x y : Power n) : Weight n := fun i => (x i : Int) - (y i : Int)

def l1At (z : Weight n) : List (Fin n) → Int
  | [] => 0
  | i :: is => ((z i).natAbs : Int) + l1At z is

def l1 (z : Weight n) : Int := l1At z (List.finRange n)

def signedAt (w z : Weight n) : List (Fin n) → Int
  | [] => 0
  | i :: is => w i * z i + signedAt w z is

def signed (w z : Weight n) : Int := signedAt w z (List.finRange n)

/-- The strict radius in the sign-preservation theorem is 2N+1. -/
def Preserves (w v : Weight n) (N : Int) : Prop :=
  ∀ z, l1 z < 2 * N + 1 → (signed w z < 0 ↔ signed v z < 0)

theorem l1_delta (x y : Power n) : l1 (delta x y) ≤ mass x + mass y := by
  unfold l1 mass
  generalize List.finRange n = is
  induction is with
  | nil => simp [l1At, massAt]
  | cons i is ih =>
    rw [l1At, massAt, massAt]
    unfold delta at *
    omega

theorem signed_delta (w : Weight n) (x y : Power n) :
    signed w (delta x y) = dot w x - dot w y := by
  unfold signed dot
  generalize List.finRange n = is
  induction is with
  | nil => simp [signedAt, dotAt]
  | cons i is ih =>
    rw [signedAt, dotAt, dotAt, ih]
    simp only [delta, Int.mul_sub]
    omega

theorem Preserves.lt (hp : Preserves w v N) (hx : mass x ≤ N) (hy : mass y ≤ N) :
    dot w x < dot w y ↔ dot v x < dot v y := by
  have hr := l1_delta x y
  have he := hp (delta x y) (by omega)
  rw [signed_delta, signed_delta] at he
  omega

theorem Preserves.le (hp : Preserves w v N) (hx : mass x ≤ N) (hy : mass y ≤ N) :
    dot w x ≤ dot w y ↔ dot v x ≤ dot v y := by
  have := hp.lt hy hx
  omega

end WScaling

end

section
/-
Exact separation of auxiliary monomials. Here n counts original variables, m
counts auxiliary variables, and N is the matrix-order total-degree bound.
-/

namespace WScaling

variable {n m : Nat} {K : Type} {N : Int}
variable {w : Weight n} {g : Support (n+m) K}

def orig (x : Power (n+m)) : Power n := fun i => x (Fin.castAdd m i)
def extra (x : Power (n+m)) : Power m := fun j => x (Fin.natAdd n j)

def restrictTerm (x : Term (n+m) K) : Term n K := ⟨orig x.key, x.coeff⟩

/-- Set the m auxiliary labels equal to zero, retaining coefficient data. -/
def restrict (g : Support (n+m) K) : Support n K :=
  (g.filter (fun a => decide (mass (extra a.key) = 0))).map restrictTerm

def extendBy (w : Weight n) (m : Nat) (p : Int) : Weight (n+m) :=
  Fin.addCases (motive := fun _ => Int) w (fun _ => p)

def barrier (w : Weight n) (N : Int) : Int := N * norm w

def guardWeight (w : Weight n) (m : Nat) (N : Int) : Weight (n+m) :=
  extendBy w m (-(2 * barrier w N) - 1)

theorem range_split (n m : Nat) : List.finRange (n + m) =
    (List.finRange n).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd n) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp [hi])]
      apply Fin.ext
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      apply Fin.ext
      simp
      omega

theorem dotAt_append (w : Weight n) (x : Power n) (a b : List (Fin n)) :
    dotAt w x (a ++ b) = dotAt w x a + dotAt w x b := by
  induction a with
  | nil => simp [dotAt]
  | cons i a ih => simp only [List.cons_append, dotAt, ih]; omega

theorem dotAt_map {h : Nat} (w : Weight n) (x : Power n) (p : Fin h → Fin n)
    (a : List (Fin h)) :
    dotAt w x (a.map p) = dotAt (fun i => w (p i)) (fun i => x (p i)) a := by
  induction a with
  | nil => rfl
  | cons i a ih => simp only [List.map_cons, dotAt, ih]

theorem dot_constant (p : Int) (x : Power n) : dot (fun _ => p) x = p * mass x := by
  unfold dot mass
  generalize List.finRange n = is
  induction is with
  | nil => simp [dotAt, massAt]
  | cons i is ih => simp only [dotAt, massAt, ih, Int.mul_add]

theorem dot_extend (w : Weight n) (p : Int) (x : Power (n+m)) :
    dot (extendBy w m p) x = dot w (orig x) + p * mass (extra x) := by
  rw [← dot_constant]
  unfold dot
  rw [range_split, dotAt_append, dotAt_map, dotAt_map]
  simp only [extendBy, Fin.addCases_left, Fin.addCases_right]
  rfl

theorem mass_split (x : Power (n+m)) : mass x = mass (orig x) + mass (extra x) := by
  have he : extendBy (fun _ : Fin n => 1) m 1 = fun _ => 1 := by
    funext i
    cases i using Fin.addCases <;> simp [extendBy]
  have hd := dot_extend (fun _ : Fin n => 1) 1 x
  rw [he, dot_constant, dot_constant] at hd
  simpa using hd

theorem massAt_nonneg (x : Power n) (is : List (Fin n)) : 0 ≤ massAt x is := by
  induction is with
  | nil => exact Int.le_refl _
  | cons i is ih => rw [massAt]; omega

theorem mass_nonneg (x : Power n) : 0 ≤ mass x := massAt_nonneg _ _

theorem massAt_entry (x : Power n) (is : List (Fin n)) (i : Fin n) (h : i ∈ is) :
    (x i : Int) ≤ massAt x is := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rw [massAt]
    rcases List.mem_cons.mp h with rfl | hm
    · have := massAt_nonneg x is
      omega
    · have := ih hm
      omega

theorem mass_zero (x : Power n) : mass x = 0 ↔ ∀ i, x i = 0 := by
  constructor
  · intro hx i
    have h := massAt_entry x _ i (List.mem_finRange i)
    unfold mass at hx
    omega
  · intro hx
    unfold mass
    generalize List.finRange n = is
    induction is with
    | nil => rfl
    | cons i is ih => simp [massAt, hx, ih]

theorem dot_norm (w : Weight n) (x : Power n) :
    -(mass x * norm w) ≤ dot w x ∧ dot w x ≤ mass x * norm w := by
  unfold dot mass
  generalize List.finRange n = is
  induction is with
  | nil => simp [dotAt, massAt]
  | cons i is ih =>
    have h := le_norm w i
    have hlo := Int.mul_le_mul_of_nonneg_right (show -(norm w : Int) ≤ w i by omega)
      (Int.natCast_nonneg (x i))
    have hhi := Int.mul_le_mul_of_nonneg_right (show w i ≤ (norm w : Int) by omega)
      (Int.natCast_nonneg (x i))
    rw [Int.neg_mul] at hlo
    rw [massAt, dotAt, Int.add_mul, Int.mul_comm (x i : Int)]
    omega

theorem guard_bounds (w : Weight n) {x : Power (n+m)} (hm : mass x ≤ N) :
    (mass (extra x) = 0 →
      dot (guardWeight w m N) x = dot w (orig x) ∧
      -barrier w N ≤ dot (guardWeight w m N) x) ∧
    (mass (extra x) ≠ 0 → dot (guardWeight w m N) x ≤ -barrier w N - 1) := by
  rw [guardWeight, dot_extend]
  have ho := mass_nonneg (orig x)
  have he := mass_nonneg (extra x)
  have ht := mass_split x
  have hw := dot_norm w (orig x)
  have hb : mass (orig x) * norm w ≤ barrier w N :=
    Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  have hn : 0 ≤ barrier w N := Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
  constructor
  · intro h
    rw [h, Int.mul_zero]
    omega
  · intro h
    have hneg : 0 ≤ 2 * barrier w N + 1 := by omega
    have hc := Int.mul_le_mul_of_nonneg_left (show 1 ≤ mass (extra x) by omega) hneg
    rw [Int.mul_one] at hc
    rw [show -(2 * barrier w N) - 1 = -(2 * barrier w N + 1) by omega, Int.neg_mul]
    omega

def restore (m : Nat) (r : Result (n+m) K) : Result n K :=
  ⟨r.degree, r.face.map restrictTerm⟩

theorem guard_threshold {r : Result (n+m) K} (ht : TotalBound g N)
    (hr : Correct g (guardWeight w m N) r) :
    r.degree < -barrier w N ↔ restrict g = ([] : Support n K) := by
  constructor
  · intro hh
    unfold restrict
    rw [List.filter_eq_nil_iff.mpr, List.map_nil]
    intro a ha hzero
    have h0 := of_decide_eq_true hzero
    have hlo := ((guard_bounds w (ht a ha)).1 h0).2
    have hhi := hr.1 a ha
    omega
  · intro he
    obtain ⟨a, ha, hv⟩ := hr.witness
    have hn : mass (extra a.key) ≠ 0 := by
      intro h0
      have hm : restrictTerm a ∈ (restrict g : Support n K) :=
        List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true h0⟩, rfl⟩
      rw [he] at hm
      contradiction
    have := (guard_bounds w (ht a ha)).2 hn
    omega

theorem guard_restore {r : Result (n+m) K} (ht : TotalBound g N)
    (hr : Correct g (guardWeight w m N) r) (hh : -barrier w N ≤ r.degree) :
    Correct (restrict g) w (restore m r) := by
  constructor
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hb, hz⟩ := List.mem_filter.mp hb
    have he := ((guard_bounds w (ht b hb)).1 (of_decide_eq_true hz)).1
    change dot w (orig b.key) ≤ r.degree
    rw [← he]
    exact hr.1 b hb
  constructor
  · simp [restore, hr.2.1]
  · simp only [restore, restrict, hr.2.2, List.filter_map, List.filter_filter, Function.comp_def]
    congr 1
    apply List.filter_congr
    intro a ha
    have hg := guard_bounds w (ht a ha)
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, restrictTerm]
    by_cases hz : mass (extra a.key) = 0
    · rw [(hg.1 hz).1]
      simp [hz]
    · have := hg.2 hz
      omega

end WScaling

end

section
/-
Projection of a reduced augmented support is reduced. The solver also covers
an empty augmented support, though an independent free dummy matrix precludes it.
-/

namespace WScaling

variable {n m : Nat} {K : Type} {d N : Int}
variable {g : Support (n+m) K} {w v : Weight n}

theorem key_ext {x y : Power (n+m)} (h0 : orig x = orig y)
    (hx : mass (extra x) = 0) (hy : mass (extra y) = 0) : x = y := by
  funext i
  cases i using Fin.addCases with
  | left j => exact congrFun h0 j
  | right j => exact ((mass_zero _).mp hx j).trans ((mass_zero _).mp hy j).symm

end WScaling

end
