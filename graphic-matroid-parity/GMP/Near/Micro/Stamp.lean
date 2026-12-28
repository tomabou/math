import GMP.Near.Micro.Tile

/-!
# Constant-time extraction for a fixed number of chunks

Each step reads one table entry and uses division, remainder,
comparison, multiplication and addition. The number of chunks is
a fixed program parameter, independent of the number of vertices.
-/

namespace GMP.Near.Micro

open GMP.Near.Fixed GMP.Queries.Digit

abbrev Request := Tile × ℕ × ℕ
abbrev Stamp := ℕ × Chip

def append (v : Request × Stamp) : Stamp :=
  let t := v.1.1
  let a := v.2.1
  let j := v.1.2.1/a%t.1
  let k := v.1.2.2/a%t.1
  let h := read t j k
  (a*t.1,concat v.2.2.1 h.1,combinePeak a v.2.2.2 h.2)

def stamp : ℕ → Request → Stamp
  | 0, _ => (1,start)
  | k+1, v => append (v,stamp k v)

def updateFormula : Formula Bit append := by fixed_formula

def stampFormula : ∀ k, Formula Bit (stamp k)
  | 0 => .pure (.pair .index (.pair (.pair .index .index) .index))
    (.lit (.pair .index (.pair (.pair .index .index) .index)) (1,start))
  | k+1 => (stampFormula k).save updateFormula

def extract (k : ℕ) (v : Request) := (stamp k v).2.1
def difference (k : ℕ) (v : Request) := (stamp k v).2.2

def extractFormula (k : ℕ) : Formula Bit (extract k) :=
  ((stampFormula k).right (.pair (.pair .index .index) .index)).left (.pair .index .index)

def differenceFormula (k : ℕ) : Formula Bit (difference k) :=
  ((stampFormula k).right (.pair (.pair .index .index) .index)).right .index

variable {s : ℕ} {t : Tile}

theorem Built.stamp (h : Built s t) (k x y : ℕ) :
    Micro.stamp k (t,x,y) = (2^(s*k),result (s*k) x y) := by
  induction k with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih =>
    rw [Micro.stamp,ih,Nat.mul_succ]
    have chip := h.read (hx := Nat.mod_lt (high x (s*k)) (two_pos s))
      (hy := Nat.mod_lt (high y (s*k)) (two_pos s))
    simp only [result,pack_mod,peak_mod] at chip
    simp only [append,h.base,Micro.base,← Nat.pow_add]
    unfold high at chip
    rw [chip]
    simp only [result,pack_join (s*k) s,peak_join (s*k) s]
    rfl

theorem Built.extract (h : Built s t) (k x y : ℕ) :
    Micro.extract k (t,x,y) = pack (s*k) x y := by rw [Micro.extract,h.stamp]; rfl

theorem Built.difference (h : Built s t) (k x y : ℕ) :
    Micro.difference k (t,x,y) = peak (s*k) x y := by rw [Micro.difference,h.stamp]; rfl

end GMP.Near.Micro
