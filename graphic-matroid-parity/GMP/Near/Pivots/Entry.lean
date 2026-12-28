import GMP.Near.Pivots.Search

/-! # Obtaining the four parts of the replay input -/

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Replay (Sheet Deck Ranks)

abbrev Input := (ℕ × Ranks) × Line × Line
abbrev Data := Ranks × Ranks × Array Bit
abbrev Bundle := Deck × Book × Book

def size (z : Input) := 2*z.1.1
def fromTop (z : Input × ℕ) := (token z.1.2.1 z.2).2
def fromBot (z : Input × ℕ) := (token z.1.2.2 z.2).2
def entry (z : Input × ℕ) :=
  let i := z.2/size z.1
  let j := z.2%size z.1
  paired (token z.1.2.1 i,token z.1.2.2 j)

def sizeCode : Formula Bit size := by fixed_formula
def areaCode : Formula Bit (fun z => size z*size z) := by fixed_formula
def topCode : Formula Bit fromTop := by fixed_formula
def botCode : Formula Bit fromBot := by fixed_formula
def entryCode : Formula Bit entry := by fixed_formula [pairedCode]

def tables := Fixed.both (table sizeCode topCode (0,0,0,0))
  (Fixed.both (table sizeCode botCode (0,0,0,0)) (table areaCode entryCode 0))

theorem checkedTables : Checked Bit (fun z => keep z (tables z)) :=
  Fixed.checkedBoth (checkedTable _ _ _) (Fixed.checkedBoth (checkedTable _ _ _) (checkedTable _ _ _))

def sheet (z : Input) (v : Data) : Sheet := (z.1.1,v.1,v.2.1,z.1.2,v.2.2)

structure Records (z : Input) (s : Sheet) : Prop where
  days : s.1 = z.1.1
  extra : s.2.2.2.1 = z.1.2
  top : ∀ i < size z, Replay.top s i = (token z.2.1 i).2
  bot : ∀ i < size z, Replay.bot s i = (token z.2.2 i).2
  bits : ∀ i < size z, ∀ j < size z, Replay.pivot s i j = paired (token z.2.1 i,token z.2.2 j)

theorem record {z : Input} {v : Data}
    (a : Fixed.Exact (size z) (fun i => fromTop (z,i)) v.1)
    (b : Fixed.Exact (size z) (fun i => fromBot (z,i)) v.2.1)
    (c : Fixed.Exact (size z*size z) (fun i => entry (z,i)) v.2.2) :
    Records z (sheet z v) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro i hi
    change Near.Short.pos v.1 i = _
    rw [Short.pos,a.cell i hi]
    rfl
  · intro i hi
    change Near.Short.pos v.2.1 i = _
    rw [Short.pos,b.cell i hi]
    rfl
  exact Replay.stores c (A := fun i j => paired (token z.2.1 i,token z.2.2 j))
    (by
      intro i hi j hj
      obtain ⟨u,v⟩ := Replay.split hi hj
      simp only [entry,u,v])

theorem tables_spec : ∃ C : ℕ, ∀ z,
    Records z (sheet z (tables z).1) ∧ (tables z).2 ≤ C*(z.1.1+1)^2 := by
  obtain ⟨A,l⟩ := table_spec sizeCode topCode (0,0,0,0)
  obtain ⟨B,r⟩ := table_spec sizeCode botCode (0,0,0,0)
  obtain ⟨C,k⟩ := table_spec areaCode entryCode 0
  refine ⟨A*2+B*2+C*4+4,?_⟩
  intro z
  obtain ⟨a,d⟩ := l z
  obtain ⟨b,e⟩ := r z
  obtain ⟨c,g⟩ := k z
  simp only [tables,Fixed.both,Cost.bind,ret]
  refine ⟨record a b c,?_⟩
  have cap : size z+1 ≤ 2*(z.1.1+1)^2 := by unfold size; nlinarith
  have sq : size z*size z+1 ≤ 4*(z.1.1+1)^2 := by unfold size; nlinarith
  have := d.trans (Nat.mul_le_mul_left A cap)
  have := e.trans (Nat.mul_le_mul_left B cap)
  have := g.trans (Nat.mul_le_mul_left C sq)
  have : 0 < (z.1.1+1)^2 := by positivity
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc A,Nat.mul_assoc B,Nat.mul_assoc C]
  omega

end GMP.Near.Pivots

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Replay (Sheet Deck Ranks)

variable {X Y Z W : Type}

def alongside (p : X → Run Y) (q : Z → Run W) (v : X × Z) :=
  Cost.bind (p v.1) fun y => keep y (q v.2)

theorem checkedAlongside {p : X → Run Y} {q : Z → Run W}
    (h : Checked Bit p) (k : Checked Bit q) : Checked Bit (alongside p q) :=
  .pipe (.input .swap (.frame h)) (.input .swap (.frame k))

def merge (v : Input × Data) := (sheet v.1 v.2,v.1.2)
def finish := alongside Replay.prepare (alongside store store)
def build (z : Input) := Cost.bind (tables z) fun v => finish (merge (z,v))

theorem checkedBuild : Checked Bit build := by
  have mv : Move Bit merge := by unfold merge sheet; certify_cost
  have endStep : Checked Bit finish :=
    checkedAlongside Replay.checkedPrepare (checkedAlongside checkedStore checkedStore)
  exact .pipe checkedTables (.input mv endStep)

structure Built (z : Input) (p : Bundle) : Prop where
  ready : Replay.Ready p.1
  records : Records z p.1.1
  upper : p.2.1.1 = z.2.1
  lower : p.2.2.1 = z.2.2
  upOrder : Sorted z.2.1 p.2.1.2
  loOrder : Sorted z.2.2 p.2.2.2

theorem price {A B C t i j k l : ℕ}
    (h : i ≤ A*(t+1)^2) (s : j ≤ B*(t+1)^3)
    (p : k ≤ C*(2*t+1)^2) (q : l ≤ C*(2*t+1)^2) :
    i+(j+(k+l+1)+1)+1 ≤ (A+B+C*4+C*4+3)*(t+1)^3 := by
  have pos : 0 < (t+1)^3 := by positivity
  have sq : (t+1)^2 ≤ (t+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have box : (2*t+1)^2 ≤ 4*(t+1)^3 :=
    (show (2*t+1)^2 ≤ 4*(t+1)^2 by nlinarith).trans (Nat.mul_le_mul_left _ sq)
  have := h.trans (Nat.mul_le_mul_left A sq)
  have := p.trans (Nat.mul_le_mul_left C box)
  have := q.trans (Nat.mul_le_mul_left C box)
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem assemble {z : Input} {v : Data}
    {p : Deck} (h : Records z (sheet z v))
    (q : p.1 = sheet z v) (s : Replay.Ready p)
    {a b : Book} (l : a.1 = z.2.1) (r : b.1 = z.2.2)
    (u : Sorted z.2.1 a.2) (w : Sorted z.2.2 b.2) :
    Built z (p,a,b) := ⟨s,q.symm ▸ h,l,r,u,w⟩

theorem build_spec : ∃ C : ℕ, ∀ z : Input, z.2.1.size = size z → z.2.2.size = size z →
    Built z (build z).1 ∧ (build z).2 ≤ C*(z.1.1+1)^3 := by
  obtain ⟨A,t⟩ := tables_spec
  obtain ⟨B,u⟩ := Replay.prepare_spec
  obtain ⟨C,w⟩ := store_spec
  refine ⟨A+B+C*4+C*4+3,?_⟩
  intro z upper lower
  obtain ⟨h,i⟩ := t z
  obtain ⟨q,s,j⟩ := u (sheet z (tables z).1)
  obtain ⟨l,o,k⟩ := w z.2.1
  obtain ⟨r,d,m⟩ := w z.2.2
  rw [upper] at k
  rw [lower] at m
  simp only [build,Cost.bind,finish,alongside,merge,Reduction.ArrayCode.keep]
  exact ⟨assemble h q s l r o d,price i j k m⟩

end GMP.Near.Pivots

/-!
# The letters on a face

The two dictionary searches use the opposite pivot file. The
resulting sixth-order tuple consists of four unmodified ranks
and two singleton addresses.
-/

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Replay (Sheet Deck Ranks Letters Path)

attribute [local irreducible] search

def job (b : Bool) (z : Bundle × Token) : Job :=
  ((if b then z.1.2.1 else z.1.2.2),z.1.1.2.1,b,z.2)

def scan (b : Bool) (z : Bundle × Token) := search (job b z)
def code (b : Bool) (z : Bundle × Token) := keep z.2.2 (scan b z)

theorem checkedScan (b : Bool) : Checked Bit (fun z => keep z (scan b z)) := by
  cases b
  · have pre : Move Bit (fun z : Bundle × Token => ((z.1.1,z.1.2.1),job false z)) := by
      simp only [job,Bool.false_eq_true,↓reduceIte]
      certify_cost
    have post : Move Bit (fun z : (Deck × Book) × Job =>
        ((z.1.1,z.1.2,z.2.1),z.2.2.2.2)) := by certify_cost
    exact checkedFocus pre post (fun _ => rfl) checkedSearch
  have pre : Move Bit (fun z : Bundle × Token => ((z.1.1,z.1.2.2),job true z)) := by
    simp only [job,↓reduceIte]
    certify_cost
  have post : Move Bit (fun z : (Deck × Book) × Job =>
      ((z.1.1,z.2.1,z.1.2),z.2.2.2.2)) := by certify_cost
  exact checkedFocus pre post (fun _ => rfl) checkedSearch

theorem checkedCode (b : Bool) : Checked Bit (fun z => keep z (code b z)) := by
  have mv : Move Bit (fun z : (Bundle × Token) × Replay.Pair => (z.1,z.1.2.2,z.2)) :=
    by certify_cost
  exact .output (checkedScan b) mv

variable {J : Type} {h : Path J} {p : Bundle} {x y : J} {u v : Token}

structure Loaded (h : Path J) (p : Bundle) : Prop where
  exact : Replay.Exact h p.1
  up : Indexed p.2.1 p.1.2.1
  low : Indexed p.2.2 p.1.2.1
  sizeUp : p.2.1.1.size = 2*p.1.1.1
  sizeLo : p.2.2.1.size = 2*p.1.1.1
  top : ∀ i < 2*p.1.1.1, Replay.top p.1.1 i = (token p.2.1.1 i).2
  bot : ∀ i < 2*p.1.1.1, Replay.bot p.1.1 i = (token p.2.2.1 i).2

def Accurate (a : Line) (b : Bool) (u : Token) (i : ℕ) :=
  if matchAt u (token a i) then revised a b u i else realized a b u i

structure High (h : Path J) (p : Bundle) (x : J) (u : Token) : Prop where
  live : h.upper p.1.1.1 x
  correct : ∀ i < p.1.1.1, ∀ b, Accurate p.2.2.1 false u (Replay.slot i b) =
    h.value 0 x (h.bottom i b)

structure Low (h : Path J) (p : Bundle) (y : J) (v : Token) : Prop where
  live : h.lower p.1.1.1 y
  correct : ∀ i < p.1.1.1, ∀ b, Accurate p.2.1.1 true v (Replay.slot i b) =
    h.value 0 (h.top i b) y

theorem high (a : Loaded h p) (t : High h p x u) {e : Replay.Pair}
    (r : Active p.2.2.1 false u e) : Replay.First h p.1.1 x u.2 e := by
  refine ⟨⟨r.1.trans_eq a.sizeLo,r.2.1.trans_eq a.sizeLo⟩,?_⟩
  intro i hi b
  have l := Replay.slot_lt hi b
  rw [a.bot _ l,← t.correct i hi b]
  exact r.2.2 _ (l.trans_eq a.sizeLo.symm)

theorem low (a : Loaded h p) (t : Low h p y v) {e : Replay.Pair}
    (r : Active p.2.1.1 true v e) : Replay.Last h p.1.1 y v.2 e := by
  refine ⟨⟨r.1.trans_eq a.sizeUp,r.2.1.trans_eq a.sizeUp⟩,?_⟩
  intro i hi b
  have l := Replay.slot_lt hi b
  rw [a.top _ l,← t.correct i hi b]
  exact r.2.2 _ (l.trans_eq a.sizeUp.symm)

theorem letters_spec : ∃ C : ℕ, ∀ {J : Type} {h : Path J} {p : Bundle}, Loaded h p →
    (∀ {x u}, High h p x u → let c := code false (p,u)
      Replay.First h p.1.1 x c.1.1 c.1.2 ∧ c.2 ≤ C*Replay.access p.1.1) ∧
    (∀ {y v}, Low h p y v → let c := code true (p,v)
      Replay.Last h p.1.1 y c.1.1 c.1.2 ∧ c.2 ≤ C*Replay.access p.1.1) := by
  obtain ⟨C,w⟩ := search_spec
  refine ⟨C,?_⟩
  intro J h p a
  constructor
  · intro x u t
    obtain ⟨r,b⟩ := w a.low false u
    exact ⟨high a t r,b.trans_eq (by rw [a.exact.2.1.depth]; rfl)⟩
  intro y v t
  obtain ⟨r,b⟩ := w a.up true v
  exact ⟨low a t r,b.trans_eq (by rw [a.exact.2.1.depth]; rfl)⟩

end GMP.Near.Pivots

/-! # The charged individual contact -/

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Replay (Sheet Deck Ranks Letters Path)

attribute [local irreducible] code Replay.individual

abbrev Call := Bundle × Token × Token

def ends := Fixed.both (fun z : Call => code false (z.1,z.2.1))
  (fun z => code true (z.1,z.2.2))

theorem checkedEnds : Checked Bit (fun z => keep z (ends z)) := by
  have l : Move Bit (fun z : Call => (z.2,z.1,z.2.1)) := by certify_cost
  have r : Move Bit (fun z : Call => (z.2,z.1,z.2.2)) := by certify_cost
  have post : Move Bit (fun z : (Token × Token) × Bundle × Token => (z.2.1,z.1)) :=
    by certify_cost
  exact Fixed.checkedBoth (checkedFocus l post (fun _ => rfl) (checkedCode false))
    (checkedFocus r post (fun _ => rfl) (checkedCode true))

def compose (z : Call × Letters × Letters) : Replay.Argument :=
  (z.2.1,z.2.2,paired z.1.2)

def composeCode : Formula Bit compose := by fixed_formula [pairedCode]
def args (z : Call) :=
  Cost.bind (ends z) fun q => Cost.bind (composeCode.run (z,q)) ret

theorem checkedArgs : Checked Bit (fun z => keep z (args z)) :=
  Replay.checkedVia checkedEnds composeCode

def read (z : Call × Replay.Argument) := Replay.individual (z.1.1.1,z.2)
def contact := Fixed.pass args read

theorem checkedRead : Checked Bit (fun z => keep z (read z)) := by
  have pre : Move Bit (fun z : Call × Replay.Argument =>
      ((z.1.1.2,z.1.2),z.1.1.1,z.2)) := by certify_cost
  have post : Move Bit (fun z : ((Book × Book) × Token × Token) × Replay.Call =>
      (((z.2.1,z.1.1),z.1.2),z.2.2)) := by certify_cost
  exact checkedFocus pre post (fun _ => rfl) Replay.checkedIndividual

theorem checkedContact : Checked Bit (fun z => keep z (contact z)) :=
  checkedPass checkedArgs checkedRead

theorem contact_spec : ∃ C : ℕ, ∀ {J : Type} {h : Path J} {p x y u v},
    Loaded h p → High h p x u → Low h p y v → paired (u,v) = h.value 0 x y →
    let z := contact (p,u,v)
    z.1 = h.value p.1.1.1 x y ∧ z.2 ≤ C*Replay.access p.1.1 := by
  obtain ⟨A,a⟩ := letters_spec
  obtain ⟨B,b⟩ := Replay.individual_spec
  obtain ⟨C,c⟩ := composeCode.bounded
  refine ⟨2*A+B+C+5,?_⟩
  intro J h p x y u v ok high low old
  obtain ⟨l,lc⟩ := (a ok).1 high
  obtain ⟨r,rc⟩ := (a ok).2 low
  obtain ⟨val,cost⟩ := b ok.exact high.live low.live l r
  rw [← old] at val cost
  simp only [Prod.mk.eta] at cost
  have price := c ((p,u,v),(code false (p,u)).1,(code true (p,v)).1)
  have pos : 0 < Replay.access p.1.1 := Nat.succ_pos _
  have := Nat.mul_le_mul_left C pos
  simp only [contact,Fixed.pass,args,ends,Fixed.both,Cost.bind,ret,composeCode.value,read,compose]
  refine ⟨val,?_⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
  omega

end GMP.Near.Pivots
