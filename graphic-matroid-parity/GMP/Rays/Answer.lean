import GMP.Tour.Probe
import GMP.Near.Fixed.Compile

/-!
# Stamping an edge with its current two ranks

A ticket consists of a side and a one-based edge number. The
absent name reads token zero twice. Its contribution to every
crossing test therefore cancels.
-/

namespace GMP.Rays

open GMP.Queries.Digit GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode

variable {E X Y : Type} {n m c d i j k : ℕ}
  {reader : E → Digit} {e : E} {rank : ℕ → ℕ}

abbrev Ticket := Bool × ℕ
abbrev Stamp := Bool × ℕ × ℕ

def endpoints (z : ℕ × Ticket) : ℕ × ℕ :=
  if z.2.2 = 0 then (0,0)
  else (arc (z.1+1) (z.2.2-1) false,arc (z.1+1) (z.2.2-1) true)

def arcCode : Formula Bit endpoints := by fixed_formula

def imprint (rank : ℕ → ℕ) (n : ℕ) (u : Ticket) : Stamp :=
  let v := endpoints (n,u)
  (u.1,rank v.1,rank v.2)

abbrev Ask (X : Type) := ℕ × X

def stamp (f : Digit) (z : Ask Ticket) :=
  Cost.bind (arcCode.run z) fun v =>
  Cost.bind (f v.1) fun i =>
  Cost.bind (f v.2) fun j =>
  ret (z.2.1,i,j)

def Reads (reader : E → Digit)
    (g : Digit → Ask X → Run Y) :=
  Checked Bit (fun z : E × Ask X => keep z.1 (g (reader z.1) z.2))

theorem stamp_checked (fetch : RankReader Bit reader) :
    Reads reader stamp := by
  unfold Reads stamp
  apply letKeep
  · exact .input (.snd .arg) arcCode.check
  have first := (fetch.left (X := Ask Ticket)).left (X := ℕ × ℕ)
  have last := first.left (X := ℕ)
  have out : Move Bit (fun z : (((E × Ask Ticket) × ℕ × ℕ) × ℕ) × ℕ =>
      (z.1.1.1.1,z.1.1.1.2.2.1,z.1.2,z.2)) := by certify_cost
  exact .pipe (first.atIndex (.fst (.snd .arg)))
    (.pipe (last.atIndex (.snd (.snd (.fst .arg)))) (.value out))

def Allowed (n m : ℕ) (u : Ticket) := u.2 ≤ 2*m+n

theorem bounds {u : Ticket} (a : Allowed n m u) :
    (endpoints (n,u)).1 < room n m ∧ (endpoints (n,u)).2 < room n m := by
  unfold endpoints
  split
  · simp [room]
  next live =>
    change u.2 ≠ 0 at live
    have bound : u.2-1 < 2*m+n := by unfold Allowed at a; omega
    exact ⟨arc_lt _ bound false,arc_lt _ bound true⟩

theorem stamp_spec {f : Digit} {u : Ticket}
    (h : ReadsRank (room n m) c f rank) (a : Allowed n m u) :
    let z := stamp f (n,u)
    z.1 = imprint rank n u ∧ z.2 ≤ (arcCode.run (n,u)).2 + 2*c+3 := by
  obtain ⟨x,y⟩ := bounds a
  simp only [stamp,Cost.bind,arcCode.value,h.value _ x,h.value _ y,ret,imprint]
  have := h.price _ x
  have := h.price _ y
  exact ⟨trivial,by omega⟩

end GMP.Rays

/-!
# Applying the same reader to both entries of a pair

The program passes its rank data from the first invocation to the
second while retaining the unused ticket and then the first answer.
-/

namespace GMP.Rays

open GMP.Queries.Digit GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode

variable {E X Y : Type} {n m c d i j k : ℕ}
  {reader : E → Digit} {e : E} {rank : ℕ → ℕ}

variable {g : Digit → Ask X → Run Y} {f : Digit}

def twice (g : Digit → Ask X → Run Y) (f : Digit) (z : Ask (X × X)) :=
  Cost.bind (g f (z.1,z.2.1)) fun u =>
  Cost.bind (g f (z.1,z.2.2)) fun v =>
  ret (u,v)

theorem Reads.twice (ok : Reads reader g) : Reads reader (Rays.twice g) := by
  have move : Move Bit (fun z : E × Ask (X × X) =>
      ((z.2.1,z.2.2.2),z.1,z.2.1,z.2.2.1)) := by certify_cost
  have next : Move Bit (fun z : Ask X × E × Y =>
      (z.2.2,z.2.1,z.1)) := by certify_cost
  have out : Move Bit (fun z : Y × E × Y =>
      (z.2.1,z.1,z.2.2)) := by certify_cost
  unfold Reads at *
  exact .pipe (.input move (.frame ok)) (.pipe (.input next (.frame ok)) (.value out))

def Accurate (g : Digit → Ask X → Run Y) (f : Digit) (n : ℕ)
    (x : X) (y : Y) (budget : ℕ) :=
  (g f (n,x)).1 = y ∧ (g f (n,x)).2 ≤ budget

theorem Accurate.twice {x y : X} {u v : Y} (a : Accurate g f n x u c)
    (b : Accurate g f n y v d) :
    Accurate (Rays.twice g) f n (x,y) (u,v) (c+d+2) := by
  rcases a with ⟨eq,ca⟩
  rcases b with ⟨ev,cb⟩
  simp only [Accurate,Rays.twice,Cost.bind,eq,ev,ret]
  exact ⟨trivial,by omega⟩

abbrev Couple := Ticket × Ticket
abbrev Print := Stamp × Stamp

def images (rank : ℕ → ℕ) (n : ℕ) (u : Couple) : Print :=
  (imprint rank n u.1,imprint rank n u.2)

def bounded (n m : ℕ) (u : Couple) := Allowed n m u.1 ∧ Allowed n m u.2

def fee (price c : ℕ) := price+2*c+3

theorem imprint_spec (h : ReadsRank (room n m) c f rank) {u : Ticket}
    (a : Allowed n m u) (budget : ∀ z, (arcCode.run z).2 ≤ d) :
    Accurate stamp f n u (imprint rank n u) (fee d c) := by
  obtain ⟨v,s⟩ := stamp_spec h a
  exact ⟨v,s.trans (Nat.add_le_add_right (Nat.add_le_add_right (budget _) _) _)⟩

def couplePrice (d c : ℕ) := fee d c+fee d c+2

theorem couple_spec (h : ReadsRank (room n m) c f rank) {u : Couple}
    (a : bounded n m u) (budget : ∀ z, (arcCode.run z).2 ≤ d) :
    Accurate (twice stamp) f n u (images rank n u) (couplePrice d c) :=
  (imprint_spec h a.1 budget).twice (imprint_spec h a.2 budget)

end GMP.Rays

/-!
# Products of two two-coordinate vectors

Each physical entry is given by four scalar comparisons in the
current tour. The orientation is the membership bit of the current
tree. Zero tickets and equal names contribute correctly by the
binary addition law.
-/

namespace GMP.Rays

open GMP.Queries.Digit GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode

variable {E X Y : Type} {n m c d i j k : ℕ}
  {reader : E → Digit} {e : E} {rank : ℕ → ℕ}

def plus (z : Bit × Bit) := z.1 + z.2

def plusCode : Formula Bit plus :=
  ⟨fun z => Cost.fadd z.1 z.2,by certify_cost,fun _ => rfl⟩

def crossing (z : (ℕ × ℕ) × ℕ × ℕ) : Bit :=
  (cmp false z.1.1 z.2.1 + cmp false z.1.2 z.2.1) +
    (cmp false z.1.1 z.2.2 + cmp false z.1.2 z.2.2)

def crossCode : Formula Bit crossing :=
  ⟨fun z => four z.1.1 z.1.2 z.2.1 z.2.2,
    checkedFour.input (p := fun z : (ℕ × ℕ) × ℕ × ℕ => (z.1.1,z.1.2,z.2.1,z.2.2))
      (by certify_cost),by intro z; rw [four_eq]; rfl⟩

def contact (z : Stamp × Stamp) : Bit :=
  if z.1.1 then (if z.2.1 then 0 else crossing (z.1.2,z.2.2))
  else if z.2.1 then crossing (z.2.2,z.1.2) else 0

def contactCode : Formula Bit contact := by fixed_formula [crossCode]

def total (z : (Bit × Bit) × Bit × Bit) :=
  plus (plus z.1,plus z.2)

def totalCode : Formula Bit total := by fixed_formula [plusCode]

def inner (z : Print × Print) :=
  total ((contact (z.1.1,z.2.1),contact (z.1.1,z.2.2)),
    contact (z.1.2,z.2.1),contact (z.1.2,z.2.2))

def innerCode : Formula Bit inner := by fixed_formula [totalCode,contactCode]

def amended (z : (Print × Print) × Bit × Bit) :=
  plus (inner z.1,plus (z.2.2,z.2.1))

def amendCode : Formula Bit amended := by fixed_formula [innerCode,plusCode]

theorem absent_left (rank : ℕ → ℕ) (n : ℕ) (s : Bool) (v : Stamp) :
    contact (imprint rank n (s,0),v) = 0 := by
  cases s <;> cases eq : v.1 <;>
    simp [imprint,endpoints,contact,eq,crossing,CharTwo.add_self_eq_zero]

theorem symmetry (u v : Stamp) : contact (u,v) = contact (v,u) := by
  cases l : u.1 <;> cases r : v.1 <;> simp [contact,l,r]

theorem orient (rank : ℕ → ℕ) (n i j : ℕ) :
    contact (imprint rank n (true,i+1),imprint rank n (false,j+1)) =
      coord rank (arc (n+1) i false) (arc (n+1) i true)
        (arc (n+1) j false) (arc (n+1) j true) := by
  simp only [contact,imprint,endpoints,Bool.false_eq_true,ite_true,ite_false,
    Nat.add_one_ne_zero,Nat.add_sub_cancel,crossing,coord]

end GMP.Rays

/-!
# Charged current-tree correction

Eight rank reads suffice for the four tickets. The checked code
retains the rank data for subsequent calls.
-/

namespace GMP.Rays

open GMP.Queries.Digit GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode

variable {E X Y : Type} {n m c d i j k : ℕ}
  {reader : E → Digit} {e : E} {rank : ℕ → ℕ}

abbrev Order := Ask (Couple × Couple) × Bit × Bit
abbrev Duplex := Print × Print

def evaluate (f : Digit) (z : Order) : Run Bit :=
  Cost.bind (twice (twice stamp) f z.1) fun p =>
    Cost.bind (amendCode.run (p,z.2)) ret

theorem evaluate_checked (fetch : RankReader Bit reader) :
    Checked Bit (fun z : E × Order => keep z.1 (evaluate (reader z.1) z.2)) := by
  have readerProof := (stamp_checked fetch).twice.twice
  have mv : Move Bit (fun z : E × Order => (z.2.2,z.1,z.2.1)) := by certify_cost
  have index : View Bit (fun z : (Bit × Bit) × E × Duplex => (z.2.2,z.1)) := by certify_cost
  have output : Move Bit (fun z : (Bit × Bit) × E × Duplex => z.2.1) := by certify_cost
  unfold Reads at readerProof
  have first := Checked.input mv (Checked.frame readerProof)
  have last := checkedKeepMove (checkedKeepValue (amendCode.check.input index)) output
  exact .pipe first last

theorem evaluate_spec {u v : Couple} {f : Digit} (h : ReadsRank (room n m) c f rank)
    (l : bounded n m u) (r : bounded n m v)
    (p : ∀ z, (arcCode.run z).2 ≤ d) (q : ∀ z, (amendCode.run z).2 ≤ k) (s t : Bit) :
    let z := evaluate f ((n,u,v),s,t)
    z.1 = inner (images rank n u,images rank n v) + (t+s) ∧
      z.2 ≤ 2*couplePrice d c + k + 4 := by
  obtain ⟨eq,price⟩ := (couple_spec h l p).twice (couple_spec h r p)
  simp only [evaluate,Cost.bind,amendCode.value,eq,amended,plus,ret]
  have := q ((images rank n u,images rank n v),s,t)
  exact ⟨trivial,by omega⟩

end GMP.Rays
