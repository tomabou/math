import GMP.Audit.Near

/-!
# Intermediate integers in the universal short-list tables

A digit loop can form a large power even when its returned digit is
small. We bound every partial power and partial sum of each of the
three encoding schemes by the total short-table budget. The two retry
scans and the mask position are covered even at precomputed addresses
that are inconsistent with any graph.
-/

namespace GMP.Audit.Arithmetic

open GMP.Near

variable {N s p n : ℕ} {d : Tiny.Shape}

/-- The successive place values and accumulated words in radix p. -/
def Prefixes (N p n : ℕ) : Prop :=
  ∀ i ≤ n, p^i ≤ N ∧
    ∀ v : ℕ → ℕ, (∀ j < i, v j < p) → Micro.encode p v i < N

theorem prefixes (h : 0 < p) (fit : p^n ≤ N) : Prefixes N p n := by
  intro i hi
  have le := (Nat.pow_le_pow_right h hi).trans fit
  exact ⟨le,fun _ ok => (Micro.encode_lt h ok).trans_le le⟩

/-- Restrict a bound for a complete word to a shorter scan. -/
theorem Prefixes.shorten {m : ℕ} (h : Prefixes N p n) (le : m ≤ n) :
    Prefixes N p m := fun j hj => h j (hj.trans le)

/-- Bounds on the row and cut digits, four-coordinate cell index, two
masks, two chunks, and the packed predecessor queries and key strings. -/
structure Ranges (N s : ℕ) (d : Tiny.Shape) : Prop where
  packet : Prefixes N (Tiny.radix d) (d.1*5+d.2*4+33)
  cell : Prefixes N (Tiny.unitSize d) 4
  masks : Prefixes N 2 (Tiny.cells d*2)
  chunks : Prefixes N 2 (s+s)
  query : Prefixes N 2 (d.1+1)
  keys : Prefixes N (2^(d.1+1)) (d.1+1)

theorem ranges (h : Near.Audit.volume s d ≤ N) : Ranges N s d := by
  obtain ⟨_,_,t⟩ := Tiny.generate_spec
  obtain ⟨_,_,q⟩ := Short.tables_spec
  have a := (q s d.1).1
  dsimp only [Near.Audit.volume] at h
  rw [(t d).1.read.size,a.chips.table.size,a.rank.table.size,Tiny.capacity_eq] at h
  have c : Tiny.radix d^(d.1*5+d.2*4+33) * 2^(Tiny.cells d*2) ≤ N := by omega
  have x : Tiny.radix d^(d.1*5+d.2*4+33) ≤ N :=
    (Nat.le_mul_of_pos_right _ (Micro.two_pos _)).trans c
  have y : 2^(Tiny.cells d*2) ≤ N :=
    (Nat.le_mul_of_pos_left _ (pow_pos (Tiny.pos d) _)).trans c
  have z : Tiny.unitSize d^4 ≤ N :=
    (show Tiny.cells d ≤ 2^Tiny.cells d from Nat.lt_two_pow_self.le).trans
      ((Nat.pow_le_pow_right (by decide) (by omega : Tiny.cells d ≤ Tiny.cells d*2)).trans y)
  have b : Micro.span s ≤ N := by omega
  have u : Micro.Guide.capacity (Micro.Guide.header d.1) ≤ N := by omega
  have v : (2^(d.1+1))^(d.1+1) ≤ N := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos d.1))).trans u
  have g : 2^(d.1+1) ≤ N := (Nat.le_self_pow (Nat.succ_ne_zero d.1) _).trans v
  rw [Micro.span,Micro.base,← pow_add] at b
  exact ⟨prefixes (Tiny.pos d) x,prefixes (Nat.succ_pos _) z,prefixes (by decide) y,
    prefixes (by decide) b,prefixes (by decide) g,prefixes (Micro.two_pos _) v⟩

/-- The exponent supplied to the mask-bit computation is bounded for
arbitrary packed data and arbitrary row numbers. -/
theorem Ranges.mask (h : Ranges N s d) (q : Tiny.Packet) (i : ℕ) :
    Prefixes N 2 (Tiny.label (d,q,i)) := by
  apply h.masks.shorten
  have lo : Tiny.label (d,q,i) < Tiny.cells d := Tiny.label_lt _
  omega

/-- Every prefix of both successor words, including the words built on
the failure path, fits the same bound as the three complete tables. -/
theorem Ranges.retries (h : Ranges N s d) (i : ℕ) (hi : i < (Tiny.generate d).1.2.size) :
    let x := Tiny.unpack (Tiny.header d,i)
    ∀ (b : Bool) (j : ℕ), j ≤ d.1*5 →
      Micro.encode (Tiny.radix d) (Tiny.digit b (x,Tiny.find x)) j < N := by
  obtain ⟨_,_,t⟩ := Tiny.generate_spec
  rw [(t d).1.read.size] at hi
  have fit := (Near.Audit.exhaustive hi).1
  intro x b j le
  have color : (Tiny.find x).2 < Tiny.radix d := by
    unfold Tiny.find
    apply Micro.sweep_spec (fun _ (u : Tiny.Hit) => u.2 < Tiny.radix d) (Tiny.pos d)
    intro r _ u hu
    unfold Tiny.attempt
    split
    · exact Tiny.component_lt _ _ _ _
    exact hu
  apply (h.packet j (by omega)).2
  exact fun r _ => Tiny.digit_lt (x := (x,Tiny.find x)) b fit.exclusion color r

/-- One constant covers the generated arrays, their construction,
and the intermediate quantities above, for either orientation. -/
theorem short (f : Bool) (c : ℕ) :
    ∃ C, ∀ {x : Engine.Batch 4} {e : ℕ}, Engine.Fits x c e → x.tiny = true →
      ∀ {E : Type} (u : E),
      let z := Engine.shortPlan 4 f (Engine.header (x.input u))
      Near.Audit.Uniform (C*x.n) z ∧ Ranges (C*x.n) z.1.1 z.1.2 := by
  obtain ⟨C,bound⟩ := Near.Audit.uniform f c
  refine ⟨C,?_⟩
  intro x e fit small E u
  have h := bound fit small u
  exact ⟨h,ranges ((Nat.le_add_left _ _).trans h.1)⟩

end GMP.Audit.Arithmetic
