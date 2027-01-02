import NR15.Canopy.Next

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {h : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}

abbrev Entry (F : Type) := ℕ × ℕ × F

def trace (u : Pile F) (k : ℕ) : ℕ → List (Entry F)
  | 0 => []
  | a+1 => (k,u.1,(Pile.top u).2.2.1) :: trace (Pile.pop u) (Pile.top u).2.1 a

def path (u : Pile F) (k : ℕ) := trace u k u.2.1

theorem cons_path (e : 0 < u.2.1) (k : ℕ) : path u k =
    (k,u.1,(Pile.top u).2.2.1) :: path (Pile.pop u) (Pile.top u).2.1 := by
  rw [path,path,show (Pile.pop u).2.1 = u.2.1 - 1 from rfl]
  conv => lhs; arg 3; rw [← Nat.sub_add_cancel e]
  rw [trace]

theorem same (w : u.Same v) (k : ℕ) : path u k = path v k := by
  suffices ∀ m ≤ u.2.1, trace u k m = trace v k m by rw [path,path,← w.height,this _ le_rfl]
  intro m
  induction m generalizing k u v with
  | zero => intro _;rfl
  | succ m ih =>
    intro e
    rw [trace,trace,w.last (by omega),w.len,ih (w.prev (by omega)) _ (by simp [Pile.pop];omega)]

theorem add (a k t i : ℕ) (b : F) (x : Data F) :
    path (Pile.add u a k b x i) t = (t,a,b)::path u k := by
  rw [cons_path (by exact Nat.succ_pos _),← same (Pile.previous ..),Pile.top_add]
  rfl

def item (f : Replace.Packet F) (k i : ℕ) : Entry F :=
  let x := f.2.1.2 k
  (x.1,x.2.2.2.1.toNat,f.2.2 k i - if i = x.1 then 1 else 0)

def code (f : Replace.Packet F) (i : ℕ) : ℕ → List (Entry F)
  | 0 => []
  | k+1 => if (f.2.1.2 k).2.2.2.2 i then item f k i :: code f i k else code f i k

def film (f : Replace.Packet F) (i : ℕ) := code f i f.1

theorem old (h : Collect.Prefix f g) (a : k ≤ f.1) (i : ℕ) :
    code g i k = code f i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [code,item,h.flags k a,h.rows k a,ih (Nat.le_of_succ_le a)]


end NR15.Cedar
