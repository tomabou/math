import NR15.Scan.Brush
import NR15.Scan.Equal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι X Y : Type*}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}

abbrev Issue (F : Type) := Mem ℕ × Front.Job F
def raw (σ : Mem ℕ) (z : Front.Job F) : Issue F :=
  (σ,(z.1.1,down z.1.1 σ z.1.2),z.2)
def unpack (c : Issue F) : Front.Job F :=
  ((c.2.1.1,up c.2.1.1 c.1 c.2.1.2),c.2.2)

theorem Fit.unpack_raw (g : Fit z.1.1 h σ) (p : flat z.1.1 σ z.1.2) :
    unpack (raw σ z) = z := by
  simp [raw,unpack,up_down g p]

def links (s : Ids) (c : Issue F) (b : Info) :=
  let z := unpack c
  let d := c.2.1.2.2.1
  if point z < z.1.1.1.2 then
    brush s d (blank z.1.1 c.1 0 (moveLink z b))
  else if existsHit z b then store d (z.1.1.2.1 (point z)) (b.1+1) else d

def boxes (s : Ids) (c : Issue F) (b : Info) :=
  let z := unpack c
  brush s c.2.1.2.2.2 (blank z.1.1 c.1 (zeroCard 0) (recolor z b))

def record (c : Issue F) (s : Ids) (b : Info) : Desk F :=
  (book (unpack c),links s c b,boxes s c b)

theorem Fit.record (g : Fit z.1.1 h σ) (p : flat z.1.1 σ z.1.2)
    (u : point z < z.1.1.1.1) (b : Info) :
    Scan.record (raw σ z) (batch z.1.1 h σ (point z)) b =
      down z.1.1 σ (Front.write z b) := by
  have v (i) : keep z.1.1 σ i = true → take z.1.1 h σ (point z) i = true :=
    fun a => by simp [take,a]
  rw [Scan.record,links,boxes,g.unpack_raw p]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (if point z < z.1.1.1.2 then _ else _) =
      blank z.1.1 σ 0 (pointers z b)
    unfold pointers
    split
    · exact masked _ _ _ _ v
    split
    · exact one_store _ _ _ _ (g.retain u)
    rfl
  exact masked _ _ _ _ v


end NR15.Scan
