import GMP.Near.Micro.Chip

/-!
# Building the table for equal-sized chunks
-/

namespace GMP.Near.Micro

open GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Fixed GMP.Queries.Digit

abbrev Tile := ℕ × Array Chip

def base (s : ℕ) := 2^s
def span (s : ℕ) := base s*base s

def cell (v : ℕ × ℕ) := result v.1 (v.2/base v.1) (v.2%base v.1)

def baseCode : Code id base :=
  (Code.number id 2).pow (Code.fixed _ (by fixed_formula)) (Poly.param id)

def sizeCode : Code id span := baseCode.mul baseCode

def cellCode : Code Prod.fst cell := by
  let b := baseCode.left ℕ
  let i : Code (fun v : ℕ × ℕ => v.1) (fun v => v.2) := Code.fixed _ (by fixed_formula)
  let w : Code (fun v : ℕ × ℕ => v.1) (fun v => v.1) := Code.fixed _ (by fixed_formula)
  exact (w.both ((i.div b).both (i.mod b))).pre resultCode (fun _ => le_rfl)

def build := Fixed.both baseCode.run (enumerate start sizeCode cellCode)

theorem checkedBuild : Checked Bit (fun s => keep s (build s)) :=
  checkedBoth baseCode.checked
    (checkedEnumerate (.pair (.pair .index .index) .index) start sizeCode cellCode)

def read (t : Tile) (x y : ℕ) :=
  t.2[x*t.1+y]?.getD start

structure Built (s : ℕ) (t : Tile) : Prop where
  base : t.1 = Micro.base s
  table : Table (span s) (fun i => cell (s,i)) t.2

theorem Built.read {s x y : ℕ} {t : Tile} (h : Built s t) (hx : x < 2^s) (hy : y < 2^s) :
    Micro.read t x y = result s x y := by
  have fit : x*Micro.base s+y < span s := by
    refine (Nat.add_lt_add_left hy _).trans_le ?_
    change x*Micro.base s+Micro.base s ≤ Micro.base s*Micro.base s
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hx
  rw [Micro.read,h.base,h.table.read _ _ fit,cell]
  simp only [Micro.base,Nat.mul_comm x,Nat.mul_add_div (two_pos s),Nat.div_eq_of_lt hy,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hy]

theorem build_spec : ∃ c d, ∀ s,
    Built s (build s).1 ∧ (build s).2 ≤ c*(s+1)^d*(span s+1) := by
  obtain ⟨C,D,all⟩ := enumerate_spec start sizeCode cellCode
  have price : Poly id (fun s => C*(s+1)^D) := ⟨C,D,fun _ => le_rfl⟩
  obtain ⟨c,d,extra⟩ := (baseCode.time.add price).plus 2
  refine ⟨c,d,?_⟩
  intro s
  obtain ⟨tab,time⟩ := all s
  refine ⟨⟨baseCode.value s,tab⟩,?_⟩
  have high := extra s
  dsimp only [id] at high time
  have mul := Nat.mul_le_mul_right (span s)
    (show C*(s+1)^D ≤ c*(s+1)^d by omega)
  simp only [build,Fixed.both,Cost.bind,ret]
  rw [Nat.mul_succ _ (span s)] at time ⊢
  omega

end GMP.Near.Micro
