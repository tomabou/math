import GMP.Cluster.RMQ.Min

/-!
# Reading two overlapping sparse-table blocks

For count c the directory stores a power p with p ≤ c < 2p and
the start of its sparse-table level. The two extreme blocks of
length p then cover the whole query range.
-/

namespace GMP.Cluster.RMQ

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Rows := Array Interval

def cell (a : Rows) (i : ℕ) := a[i]?.getD (0,0)

def offset (K j : ℕ) := j*(K+1)

structure Floor (K c : ℕ) (d : Interval) : Prop where
  level : ∃ j : ℕ, d.1 = 2^j ∧ d.2 = offset K j
  small : d.1 ≤ c
  large : c < 2*d.1

def Directory (K : ℕ) (l : Rows) := ∀ c, Valid K c → Floor K c (cell l c)

def Level (K : ℕ) (g w : ℕ → ℕ) (a : Rows) (j b : ℕ) :=
  ∀ x, Valid b x → x+2^j ≤ K+1 →
    Minimum K g w x (x+2^j) (cell a (offset K j + x))

def Built (K : ℕ) (g w : ℕ → ℕ) (a : Rows) (J : ℕ) :=
  ∀ j ≤ J, Level K g w a j K

structure Index (K : ℕ) (g w : ℕ → ℕ) (r : RMQ) : Prop where
  keys : ∀ i, Valid K i → load r.1 i = g i
  directory : Directory K r.2.1
  table : ∃ J, K ≤ 2^J ∧ Built K g w r.2.2 J

variable {K J i j x y c : ℕ} {g w : ℕ → ℕ} {a : Rows} {d : Interval} {r : RMQ}

theorem Floor.positive (h : Floor K c d) : 0 < d.1 := by
  have := h.large
  omega

theorem Floor.read (h : Floor K c d) (hc : c ≤ K) (ht : K ≤ 2^J)
    (table : Built K g w a J) (hx : 1 ≤ x) (fit : x+d.1 ≤ K+1) :
    Minimum K g w x (x+d.1) (cell a (d.2+x)) := by
  obtain ⟨j,p,b⟩ := h.level
  have le : j ≤ J :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (p.symm.trans_le (h.small.trans (hc.trans ht)))
  have pos := h.positive
  rw [p,b]
  exact table j le x ⟨hx,by omega⟩ (by omega)

def choose (a : Rows) (d : Interval) (x c : ℕ) :=
  (best (cell a (d.2+x)) (cell a (d.2+(x+c-d.1)))).1

theorem Floor.choose (h : Floor K c d) (ht : K ≤ 2^J)
    (table : Built K g w a J) (hx : 1 ≤ x) (fit : x+c ≤ K+1) :
    Minimum K g w x (x+c) (RMQ.choose a d x c) := by
  have low := h.small
  have high := h.large
  have left := h.read (by omega) ht table hx (by omega)
  have right := h.read (x := x+c-d.1) (by omega) ht table (by omega) (by omega)
  rw [show x+c-d.1+d.1 = x+c by omega] at right
  exact left.combine right (by omega) (by omega) (by omega)

theorem read_eq (a : Rows) (i : ℕ) : Cost.read a i (0,0) = (cell a i,1) := rfl

theorem Index.readMin (h : Index K g w r) (hx : Valid K x) (hy : Valid K y) (le : x ≤ y) :
    ∃ v, Minimum K g w x (y+1) v ∧ (RMQ.readMin r x y).1 = v.2 := by
  let c := y-x+1
  let d := cell r.2.1 c
  have count : x+c = y+1 := by unfold c; omega
  have fit := hy.2
  have lo := hx.1
  have good := h.directory c ⟨by unfold c; omega,by omega⟩
  obtain ⟨J,ht,table⟩ := h.table
  have u := good.choose ht table lo (by omega)
  rw [count] at u
  refine ⟨_,u,?_⟩
  have shift : d.2+x+c-d.1 = d.2+(x+c-d.1) := by
    have small : d.1 ≤ c := good.small
    omega
  simp only [RMQ.readMin,Cost.bind,Cost.sub,Cost.add,read_eq,ret]
  change (best (cell r.2.2 (d.2+x)) (cell r.2.2 (d.2+x+c-d.1))).1.2 = _
  rw [shift]
  rfl

end GMP.Cluster.RMQ
