import NR53.HeldIssueBase
import NR53.HeldCommand

/-! Scalar commands with a fixed valid neutral query. Coefficients equal to zero need no change of basis and incur the cost of a query. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Sweep
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k p i j h r s t w c l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}

def word (t g : ℕ) (b o : Bool) (i j : ℕ) (v : F) (M : Block F)
    (u : Mem Bool) : Command F :=
  (((t,g),b,o),((i,j),v,M),u,((fun _ => (0,0)),(fun _ => 0),(fun _ => 0)),site 0,site 0)

def plain (t g : ℕ) (b : Bool) (i j : ℕ) (v : F) : Command F :=
  word t g b false i j v ((0,0),0,0) (fun _ => false)

def idleAt (F : Type) [Field F] (t : ℕ) (b : Bool) : Command F :=
  plain t 4 b 0 0 0

def instr (t : ℕ) (b : Bool) (i : ℕ) (u : ℕ × F) : Command F :=
  if u.2 = 0 then idleAt F t b else plain t 3 b i u.1 u.2

theorem fixed_word {t g i j : X → ℕ} {b o : X → Bool} {v : X → F}
    {M : X → Block F} {u : X → Mem Bool}
    (a : Fixed F t) (f : Fixed F g) (l : Fixed F b) (s : Fixed F o)
    (r : Fixed F i) (k : Fixed F j) (x : Fixed F v) (y : Fixed F M) (c : Fixed F u) :
    Fixed F (fun z => word (t z) (g z) (b z) (o z) (i z) (j z) (v z) (M z) (u z)) := by
  have z := Fixed.num (F:=F) (X:=X) 0
  have h := Fixed.lit (F:=F) (X:=X) 0
  have m := (z.pair z).pair ((Fixed.lit 1).pair h)
  exact ((a.pair f).pair (l.pair s)).pair (((r.pair k).pair (x.pair y)).pair
    (c.pair ((((z.pair h).empty).pair (z.empty.pair (Fixed.int 0).empty)).pair (m.pair m))))

theorem fixed_plain {t g i j : X → ℕ} {b : X → Bool} {v : X → F}
    (a : Fixed F t) (f : Fixed F g) (l : Fixed F b) (r : Fixed F i) (k : Fixed F j)
    (x : Fixed F v) :
    Fixed F (fun z => plain (t z) (g z) (b z) (i z) (j z) (v z)) := by
  have h := Fixed.lit (F:=F) (X:=X) 0
  exact fixed_word a f l (.bit false) r k x ((h.pair h).pair (h.pair h)) (Fixed.bit false).empty

theorem fixed_instr {t i : X → ℕ} {b : X → Bool} {u : X → ℕ × F}
    (a : Fixed F t) (l : Fixed F b) (r : Fixed F i) (x : Fixed F u) :
    Fixed F (fun z => instr (t z) (b z) (i z) (u z)) :=
  Fixed.by_test x.snd.isZero (fixed_plain a (.num 4) l (.num 0) (.num 0) (.lit 0))
    (fixed_plain a (.num 3) l r x.fst x.snd)

theorem idle_valid (u : 0 < z.1.2) : Admits z (idleAt F t b) := by
  refine ⟨by simp [idleAt,plain,word,tag],by simp [idleAt,plain,word,tag],
    by simp [idleAt,plain,word,tag],by simp [idleAt,plain,word,tag],
    by simp [idleAt,plain,word,tag],by simp [idleAt,plain,word,tag],
    by simp [idleAt,plain,word,tag],by simp [idleAt,plain,word,tag],
    by simp [idleAt,plain,word,tag],fun _ => ?_⟩
  exact ⟨⟨fun _ _ => u,fun _ _ => rfl⟩,u,u,⟨u,u⟩,⟨u,u⟩⟩

theorem instr_valid (u : 0 < z.1.2) (a : i < width z b)
    (x : r < width z b)
    (l : v ≠ 0 → Centered i r (side z b i) ∧ side z b r = site r) :
    Admits z (instr t b i (r,v)) := by
  by_cases h : v = 0
  · simpa only [instr,ite_eq_left h] using (idle_valid (b:=b) (t:=t) u)
  simp only [instr,ite_eq_right h]
  exact ⟨by simp [plain,word,tag],by simp [plain,word,tag],fun _ _ => a,fun _ _ => x,
    by simp [plain,word,tag],by simp [plain,word,tag],by simp [plain,word,tag],
    fun _ => (l h).1,fun _ => (l h).2,by simp [plain,word,tag]⟩

end NR53.Held.Online.Sweep
