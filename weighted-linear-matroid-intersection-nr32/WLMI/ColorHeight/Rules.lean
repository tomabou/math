import WLMI.ColorHeight.Raw

/-! # Compositional certificates for compiled table expressions -/
noncomputable section
namespace WLMI.ColorHeight
open History Twin WeightBits BodyHeight Design
variable {N k b : ℕ} {X Y Z : Ty} {p : Expr X Y} {q : Expr Y Z}

def budget (N : ℕ) := 2*N+1

def raw (h : 0 < N) (ι : Design.Name → Fin k) (e : Expr X Y) : Twin.Tree :=
  tree (e.impl (K:=ℚ) h ι).program

variable (h : 0 < N) (ι : Design.Name → Fin k)

theorem raw_seq (p : Expr X Y) (q : Expr Y Z) :
    raw h ι (.seq p q) = .seq (.pair (.atom .fst) (raw h ι p)) (raw h ι q) := rfl

theorem raw_pair (p : Expr X Y) (q : Expr X Z) :
    raw h ι (.pair p q) = .pair (raw h ι p) (raw h ι q) := rfl

theorem raw_ite (c : Expr X .bit) (p q : Expr X Y) :
    raw h ι (.ite c p q) = .branch (raw h ι c) (raw h ι p) (raw h ι q) := rfl

theorem raw_atom (o : Op X Y) :
    raw h ι (.atom o) = .seq (.atom .snd) (.atom (instruction (o.scalar (K:=ℚ) (N:=N)))) :=
  rfl

def Certified (p : Expr X Y) : Prop :=
  ∀ ⦃N k : ℕ⦄ (h : 0 < N) (ι : Design.Name → Fin k), Safe (budget N) (raw h ι p)

def Basic : {X Y : Ty} → Op X Y → Prop
  | _,_,.times | _,_,.recip => False
  | _,_,_ => True

private theorem basic_plain {o : Op X Y} (g : Basic o) :
    Plain (instruction (o.scalar (K:=ℚ) (N:=N))) := by
  cases o <;> first | exact False.elim g | (constructor <;> intro he <;> cases he)

macro "color_plain" : tactic =>
  `(tactic| (apply Safe.of_atoms; repeat' first | constructor | (intro h; cases h)))

theorem Certified.atom {o : Op X Y} (g : Basic o) : Certified (.atom o) := by
  intro N k h ι
  rw [raw_atom]
  exact Safe.seq (Safe.atom (by constructor <;> intro he <;> cases he)) (.atom (basic_plain g))

theorem Certified.slot (a : Design.Name) : Certified (.slot (X:=X) a) := by
  intro N k h ι
  color_plain

theorem Certified.size : Certified (.size (X:=X)) := by
  intro N k h ι
  color_plain

theorem Certified.alphabet : Certified (.alphabet (X:=X)) := by
  intro N k h ι
  color_plain

theorem Certified.seq (hp : Certified p) (hq : Certified q) : Certified (.seq p q) := by
  intro N k h ι
  rw [raw_seq]
  exact (Safe.pair (by color_plain) (hp h ι)).seq (hq h ι)

theorem Certified.pair {q : Expr X Z} (hp : Certified p) (hq : Certified q) :
    Certified (.pair p q) := by
  intro N k h ι
  rw [raw_pair]
  exact (hp h ι).pair (hq h ι)

theorem Certified.ite {c : Expr X .bit} {q : Expr X Y} (hc : Certified c)
    (hp : Certified p) (hq : Certified q) : Certified (.ite c p q) := by
  intro N k h ι
  rw [raw_ite]
  exact (hc h ι).branch (hp h ι) (hq h ι)

theorem Certified.read {p : Expr X (.tab Y)} {i : Expr X .nat}
    (hp : Certified p) (hi : Certified i) : Certified (.read p i) := by
  intro N k h ι
  change Safe _ (.seq (.pair (raw h ι p) (.seq (raw h ι i)
    (tree (addrCode (K:=ℚ) h).program))) (.atom (.read N)))
  exact ((hp h ι).pair ((hi h ι).seq (by color_plain))).seq (by color_plain)

theorem Certified.table {p : Expr (X ⊗ₜ .nat) Y} (hp : Certified p) :
    Certified (.table p) := by
  intro N k h ι
  change Safe _ (.table N (.seq (tree (vectorIn (K:=ℚ) (N:=N)
    (A:=Hub ℚ N k) (X:=X.val ℚ N)).program) (raw h ι p)))
  apply Safe.table
  exact Safe.seq (by color_plain) (hp h ι)

def cycleTree (X Y : Ty) (N k : ℕ) : Twin.Tree :=
  tree (cycleIn (K:=ℚ) (N:=N) (A:=Hub ℚ N k) (X:=X.val ℚ N) (Y:=Y.val ℚ N)).program

theorem raw_loop (p : Expr X Y) (q : Expr (X ⊗ₜ .nat ⊗ₜ Y) Y) :
    raw h ι (.loop p q) = .fold N (raw h ι p) (.seq (cycleTree X Y N k) (raw h ι q)) := rfl

theorem Certified.loop {q : Expr (X ⊗ₜ .nat ⊗ₜ Y) Y} (hp : Certified p)
    (hq : Certified q) : Certified (.loop p q) := by
  intro N k h ι
  rw [raw_loop]
  exact (hp h ι).fold (Safe.seq (by color_plain) (hq h ι))

end WLMI.ColorHeight
