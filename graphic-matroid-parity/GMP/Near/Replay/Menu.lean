import GMP.Near.Replay.Coherent
import GMP.Near.Engine

/-! # Computing the two copy numbers of an aggregate query -/

namespace GMP.Near.Replay

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode
open GMP.Near.Aggregate (Choice)

abbrev Question := (Letters × Letters) × ℕ × ℕ
abbrev Trial := Deck × Question

def select (t : ℕ) (u : Request) (j : ℕ) : Choice :=
  ((number (span t) (u,false),number (span t) (u,true)),j)

def formulate (z : Trial × Letters × Letters) :=
  select z.1.1.1.1 (z.2.1,z.2.2,z.1.2.2.1) z.1.2.2.2

def ticket (z : Trial) := codes (z.1,z.2.1.1,z.2.1.2,0)
def formCode : Formula Bit formulate := by fixed_formula
def issue (z : Trial) :=
  Cost.bind (ticket z) fun v => Cost.bind (formCode.run (z,v)) ret

theorem checkedTicket : Checked Bit (fun z => keep z (ticket z)) := by
  have pre : Move Bit (fun z : Trial => (z.2,z.1,z.2.1.1,z.2.1.2,(0:Bit))) :=
    by certify_cost
  have post : Move Bit (fun z : Question × Call => (z.2.1,z.1)) := by certify_cost
  exact checkedFocus pre post (fun _ => rfl) checkedCodes

theorem checkedIssue : Checked Bit (fun z => keep z (issue z)) :=
  checkedVia checkedTicket formCode

def fixed (t : ℕ) (u : Request) := number (span t) (u,false)

theorem copy_eq (t : ℕ) (u : Request) (j : ℕ) (b : Bool) :
    Aggregate.copy (select t u j) b = number (span t) (u,b) := by cases b <;> rfl

structure Sent (p : Deck) (q : Question) (x : Choice) : Prop where
  valid : ∀ b, Aggregate.copy x b < copies p.1.1
  ref : x.2 = q.2.2
  has : ∃ u v, Encoded p.1 p.2.2.1 q.1.1.1 q.1.1.2 u ∧
    Encoded p.1 p.2.2.1 q.1.2.1 q.1.2.2 v ∧
    ∀ b, decode (span p.1.1) (Aggregate.copy x b) = ((u,v,q.2.1),b)

def Good (p : Deck) (q : Question) :=
  fits p.1 q.1.1.2 ∧ fits p.1 q.1.2.2 ∧ q.2.1 < span p.1.1

theorem issue_spec : ∃ C : ℕ, ∀ {p q}, Ready p → Good p q →
    Sent p q (issue (p,q)).1 ∧ (issue (p,q)).2 ≤ C*access p.1 := by
  obtain ⟨A,run⟩ := encode_spec
  obtain ⟨B,t⟩ := formCode.bounded
  refine ⟨2*A+B+4,?_⟩
  intro p q ok h
  obtain ⟨one,u⟩ := run ok q.1.1.1 q.1.1.2
  obtain ⟨two,c⟩ := run ok q.1.2.1 q.1.2.2
  let a := (encode (p,q.1.1)).1
  let b := (encode (p,q.1.2)).1
  have bound : Fits p.1.1 (a,b,q.2.1) :=
    ⟨one.inside h.1,two.inside h.2.1,h.2.2⟩
  have charge := t ((p,q),a,b)
  dsimp only [a,b] at charge
  change (encode (p,q.1.1)).2 ≤ A*access p.1 at u
  change (encode (p,q.1.2)).2 ≤ A*access p.1 at c
  simp only [issue,ticket,codes,Fixed.both,Cost.bind,ret,formCode.value,formulate]
  refine ⟨⟨fun k => ?_,rfl,a,b,one,two,fun k => ?_⟩,?_⟩
  · rw [copy_eq]
    exact bound.bound k
  · rw [copy_eq]
    exact bound.read k
  have pos : 0 < access p.1 := Nat.succ_pos _
  have := Nat.mul_le_mul_left B pos
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
  omega

theorem Sent.both {p q x} (s : Sent p q x) (r : Radix.Key) :
    accepts p (Aggregate.copy x false) r ∨ accepts p (Aggregate.copy x true) r := by
  obtain ⟨u,v,_,_,e⟩ := s.has
  simp only [accepts,e,value,flag,Bool.false_eq_true,↓reduceIte,zero_add]
  by_cases z : bonus p.1 r q.2.1 + (total ((span p.1.1,p.2.2.2),u,lower p r) +
      total ((span p.1.1,p.2.2.2),v,lower p r)) = 0
  · rw [z,add_zero]
    exact Or.inr one_ne_zero
  exact Or.inl z

end GMP.Near.Replay

/-!
# Correctness of an aggregate value

Inactive summands are represented by four identical ranks and
two zero singleton addresses. They require no special case in
the probing program.
-/

namespace GMP.Near.Replay

open GMP.Queries.Digit

def blank : Letters := ((0,0,0,0),0,0)
abbrev Column (J : Type) := Bool × J

variable {J : Type} {h : Path J} {d : Sheet} {p : Deck} {r : Radix.Key}
  {u v : Letters} {x z : Column J} {y : J} {q : Question} {c : Aggregate.Choice}

def supplied (h : Path J) (d : Sheet) (x : Column J) (u : Letters) :=
  if x.1 then h.upper d.1 x.2 ∧ First h d x.2 u.1 u.2 else u = blank

def column (h : Path J) (x : Column J) (j : ℕ) (y : J) :=
  if x.1 then h.value j x.2 y else 0

theorem supplied.fits (s : supplied h d x u) : Replay.fits d u.2 := by
  unfold supplied at s
  split at s
  · exact s.2.ok
  rw [s]
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem empty_total (ok : Ready p)
    (enc : Encoded p.1 p.2.2.1 blank.1 blank.2 u) (v : Letters) :
    total ((span p.1.1,p.2.2.2),u,v) = 0 := by
  obtain ⟨z,q,rfl⟩ := enc
  have same : Order.Same (cut p.1) (width p.1) 0 0 := fun _ _ => Iff.rfl
  have x := Order.identity ok.sorted q.1 q.2.1 same
  have y := Order.identity ok.sorted q.2.2.1 q.2.2.2 same
  rw [total_eq]
  simp only [eval,indices,letters,blank,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,x,y]
  simp only [add_zero]
  rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add,← add_assoc,
    CharTwo.add_self_eq_zero,zero_add,CharTwo.add_self_eq_zero]

theorem contribution (s : Exact h p) (on : h.lower p.1.1 y) (row : Last h p.1 y r (0,0))
    (x : Column J) (l : supplied h p.1 x u) (e : Encoded p.1 p.2.2.1 u.1 u.2 v) :
    column h x 0 y + total ((span p.1.1,p.2.2.2),v,lower p r) =
      column h x p.1.1 y := by
  rw [supplied] at l
  unfold column
  split at l
  next enabled =>
    rw [ite_eq_left enabled,ite_eq_left enabled]
    exact s.1.total s.2.1.sorted s.2.1.stored s.2.2 l.1 on l.2 row e (lower_spec s.2.1 _)
  next off =>
    subst u
    rw [ite_eq_right off,ite_eq_right off,empty_total s.2.1 e,add_zero]

theorem Sent.score (sent : Sent p q c) (s : Exact h p)
    (on : h.lower p.1.1 y) (row : Last h p.1 y r (0,0))
    (a : supplied h p.1 x q.1.1) (b : supplied h p.1 z q.1.2)
    {bit : Bool} (raw : flag bit + bonus p.1 r q.2.1 = column h x 0 y + column h z 0 y) :
    accepts p (Aggregate.copy c bit) r ↔ column h x p.1.1 y + column h z p.1.1 y ≠ 0 := by
  obtain ⟨v,w,f,g,e⟩ := sent.has
  have one := contribution s on row x a f
  have two := contribution s on row z b g
  simp only [accepts,e,value]
  rw [← add_assoc,raw,add_add_add_comm,one,two]

end GMP.Near.Replay

/-!
# Borrowing one small table

A single spare descriptor suffices. The array entries are references.
Both exchanges are charged and the proof restores the entire array.
-/

namespace GMP.Near.Replay.Borrow

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Storage (S : Type) := Array S × S
abbrev Input (S X : Type) := Storage S × ℕ × X
abbrev Temp (S X : Type) := (ℕ × Array S) × S × X

variable {S X Y : Type}

def fetch (a : Storage S) (i : ℕ) := a.1[i]?.getD a.2

def begin (v : Input S X) : Run (Temp S X) :=
  let z := exchangeCell (v.2.1,v.1)
  (((v.2.1,z.1.1),z.1.2,v.2.2),z.2)

def close (v : (ℕ × Array S) × (S × X) × Y) : Run (Input S X × Y) :=
  let z := exchangeCell (v.1.1,v.1.2,v.2.1.1)
  (((z.1,v.1.1,v.2.1.2),v.2.2),z.2)

def work (p : S × X → Run Y) (v : Input S X) :=
  Cost.bind (begin v) fun a =>
  Cost.bind (keep a.1 (keep a.2 (p a.2))) close

def read (p : S × X → Run Y) (v : Input S X) :=
  let z := work p v
  (z.1.2,z.2)

theorem checkedBegin (cell : Cost.Cell Bit S) : Checked Bit (begin (S := S) (X := X)) := by
  have pre : Move Bit (fun v : Input S X => (v.2,v.2.1,v.1)) := by certify_cost
  have post : Move Bit (fun v : (ℕ × X) × Storage S => ((v.1.1,v.2.1),v.2.2,v.1.2)) :=
    by certify_cost
  exact .output (.input pre (.frame (.exchangeCell cell))) post

theorem checkedClose (cell : Cost.Cell Bit S) :
    Checked Bit (close (S := S) (X := X) (Y := Y)) := by
  have pre : Move Bit (fun v : (ℕ × Array S) × (S × X) × Y =>
      ((v.1.1,v.2.1.2,v.2.2),v.1.1,v.1.2,v.2.1.1)) := by certify_cost
  have post : Move Bit (fun v : (ℕ × X × Y) × Storage S =>
      ((v.2,v.1.1,v.1.2.1),v.1.2.2)) := by certify_cost
  exact .output (.input pre (.frame (.exchangeCell cell))) post

theorem checkedWork (cell : Cost.Cell Bit S) {p : S × X → Run Y}
    (h : Checked Bit (fun x => keep x (p x))) : Checked Bit (work p) :=
  .pipe (checkedBegin cell) (.pipe (.frame h) (checkedClose cell))

theorem back (a : Storage S) (i : ℕ) :
    let y := exchangeCell (i,a)
    y.1.2 = fetch a i ∧ (exchangeCell (i,y.1)).1 = a ∧
      y.2 ≤ 5 ∧ (exchangeCell (i,y.1)).2 ≤ 5 := by
  by_cases h : i < a.1.size
  · simp [exchangeCell,fetch,h,Array.set_getElem_self]
  simp [exchangeCell,fetch,h]

theorem work_spec (p : S × X → Run Y) (v : Input S X) :
    let z := work p v
    z.1 = (v,(p (fetch v.1 v.2.1,v.2.2)).1) ∧ z.2 ≤ (p (fetch v.1 v.2.1,v.2.2)).2+12 := by
  obtain ⟨a,b,c,d⟩ := back v.1 v.2.1
  simp only [work,begin,close,Cost.bind,Reduction.ArrayCode.keep,Prod.mk.eta,b,← a]
  exact ⟨trivial,by omega⟩

theorem checkedRead (cell : Cost.Cell Bit S) {p : S × X → Run Y}
    (h : Checked Bit (fun x => keep x (p x))) :
    Checked Bit (fun z => keep z (read p z)) := by
  have eq : (fun z => keep z (read p z)) = work p := by
    funext v
    refine Prod.ext ?_ rfl
    change (v,(work p v).1.2) = (work p v).1
    rw [(work_spec p v).1]
  rw [eq]
  exact checkedWork cell h

theorem read_spec (p : S × X → Run Y) (v : Input S X) :
    let z := read p v
    z.1 = (p (fetch v.1 v.2.1,v.2.2)).1 ∧ z.2 ≤ (p (fetch v.1 v.2.1,v.2.2)).2+12 :=
  ⟨congrArg Prod.snd (work_spec p v).1,(work_spec p v).2⟩

end GMP.Near.Replay.Borrow

/-! # Borrowing the rectangle of an original row -/

namespace GMP.Near.Replay

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Storage := Borrow.Storage Deck
abbrev State (E : Type) := Storage × E

theorem deckCell : Cost.Cell Bit Deck := by
  have num : Cost.Cell Bit ℕ := .scalar .index
  have keys : Cost.Cell Bit Ranks :=
    .ref (.scalar (.pair .index (.pair .index (.pair .index .index))))
  have bits : Cost.Cell Bit (Array Bit) := .ref (.scalar .field)
  exact .pair (.pair num (.pair keys (.pair keys (.pair keys bits))))
    (.pair num (.pair (.ref num) bits))

variable {E X Y : Type} {r : E × ℕ → ℕ}

def call (region : Formula Bit r) (i : X → ℕ) (p : Deck × X → Run Y)
    (v : State E × X) :=
  Cost.bind (region.run (v.1.2,i v.2)) fun j =>
    Borrow.read p (v.1.1,j,v.2)

theorem checkedCall (region : Formula Bit r) {i : X → ℕ} (pick : View Bit i)
    {p : Deck × X → Run Y} (h : Checked Bit (fun x => keep x (p x))) :
    Checked Bit (fun z => keep z (call region i p z)) := by
  have pre : Move Bit (fun v : (State E × X) × ℕ => (v.1.1.2,v.1.1.1,v.2,v.1.2)) :=
    by certify_cost
  have post : Move Bit (fun v : E × Borrow.Input Deck X => ((v.2.1,v.1),v.2.2.2)) :=
    by certify_cost
  have q := checkedRight (W := E) (Borrow.checkedRead deckCell h)
  exact letKeep (.input (.pair (.snd (.fst .arg)) (.comp (.snd .arg) pick)) region.check)
    (.input pre (.output q (.split post .arg)))

theorem call_spec (region : Formula Bit r) (i : X → ℕ) (p : Deck × X → Run Y) :
    ∃ C : ℕ, ∀ (v : State E × X),
    let y := p (Borrow.fetch v.1.1 (r (v.1.2,i v.2)),v.2)
    (call region i p v).1 = y.1 ∧ (call region i p v).2 ≤ y.2+C := by
  obtain ⟨C,h⟩ := region.bounded
  refine ⟨C+13,?_⟩
  intro v
  have := h (v.1.2,i v.2)
  obtain ⟨ok,c⟩ := Borrow.read_spec p (v.1.1,r (v.1.2,i v.2),v.2)
  simp only [call,Cost.bind,region.value]
  dsimp only at c
  exact ⟨ok,by omega⟩

def argument (z : Deck × Bins.Task) : Visit := (z.1,z.2.1,z.2.2.2.2)

def screen (z : Deck × Bins.Task) := probe (argument z)

theorem checkedScreenWith {p : Visit → Run Bool} (h : Checked Bit (fun z => keep z (p z))) :
    Checked Bit (fun z => keep z (p (argument z))) := by
  have pre : Move Bit (fun z : Deck × Bins.Task => (z.2,argument z)) :=
    by unfold argument; certify_cost
  have post : Move Bit (fun z : Bins.Task × Visit => (z.2.1,z.1)) := by certify_cost
  exact checkedFocus pre post (fun _ => rfl) h

theorem checkedScreen : Checked Bit (fun z => keep z (screen z)) :=
  checkedScreenWith checkedProbe

def position (u : Bins.Task) := u.2.2.1

def gate (region : Formula Bit r) : Bins.Gate (State E) :=
  ⟨call region position screen,checkedCall region (by unfold position; certify_cost) checkedScreen⟩

def threshold (z : Deck × ℕ × ℕ) := testAt z.1.1 z.2.2
def thresholdCode : Formula Bit threshold := by fixed_formula
def sample (z : Deck × ℕ × ℕ) := Cost.bind (thresholdCode.run z) ret

theorem checkedSample : Checked Bit (fun z => keep z (sample z)) :=
  .bind thresholdCode.check (.value .arg)

def picker (region : Formula Bit r) : Short.Picker (State E) :=
  ⟨call region Prod.fst sample,
    .output (checkedCall region (.fst .arg) checkedSample) (.split .fst .arg)⟩

end GMP.Near.Replay

/-! # Original rows determine all the numerical replicas -/

namespace GMP.Near.Replay

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Near.Bins (Snapshot)

variable {k t u : ℕ} {s : Source k} {f g : ℕ → Deck}

def seen (s : Source k) (f : ℕ → Deck) (i : ℕ) := f (Near.row s i).1

def menu (s : Source k) (t : ℕ) (f : ℕ → Deck) : Short.Menu where
  width := 96*t
  copies := copies t
  cuts i := testAt (seen s f i).1
  positive l i := accepts (seen s f i) l

structure Registered (s : Source k) (t : ℕ) (f : ℕ → Deck) : Prop where
  ready : ∀ i < s.2.2.size, Ready (seen s f i)
  days : ∀ i < s.2.2.size, (seen s f i).1.1 = t

theorem Registered.compatible (h : Registered s t f) (r : Aggregate.Axes) :
    Pure.Compatible s r (menu s t f) := by
  intro i hi j hj eq l _ x e
  have v : Equal (seen s f i).1 x (Short.pos r.1 j) := by
    apply equal_of_tests
    rw [h.days i hi]
    exact e
  have all := v.accept (h.ready i hi) l
  rw [show seen s f i = seen s f j by unfold seen; rw [eq]] at all
  rw [menu]
  change accepts (seen s f i) l x ↔ accepts (seen s f j) l _
  rw [show seen s f i = seen s f j by unfold seen; rw [eq]]
  exact all

theorem Registered.advances (h : Registered s t f) (le : t ≤ u)
    (old : ∀ i < s.2.2.size, Prefix (seen s f i).1 (seen s g i).1) :
    Pure.Advances s (menu s t f) (menu s u g) := by
  have bound : 96*t ≤ 96*u := Nat.mul_le_mul_left _ le
  refine ⟨bound,?_⟩
  intro i hi j hj
  change j < 96*t at hj
  refine ⟨j,hj.trans_le bound,?_⟩
  exact ((old i hi).tests (by rw [h.days i hi]; exact hj)).symm

variable {E : Type} {r : E × ℕ → ℕ} {S : Snapshot (State E)}

def Installed (s : Source k) (f : ℕ → Deck) (r : E × ℕ → ℕ) (S : Snapshot (State E)) :=
  ∀ z, S.valid z → ∀ i < s.2.2.size, Borrow.fetch z.1 (r (z.2,i)) = seen s f i

theorem reads (region : Formula Bit r) : ∃ C : ℕ, ∀ {k} {s : Source k} {f S},
    Installed s f r S → ∀ t, Pure.Reads s (menu s t f) S (picker region) C := by
  obtain ⟨A,h⟩ := call_spec region Prod.fst sample
  obtain ⟨B,t⟩ := thresholdCode.bounded
  refine ⟨B+1+A,?_⟩
  intro k s f S installed t₀ z ok i hi j _
  obtain ⟨eq,cost⟩ := h (z,i,j)
  simp only [installed z ok i hi,sample,Cost.bind,ret,thresholdCode.value] at eq cost
  have := t (seen s f i,i,j)
  change _ = testAt (seen s f i).1 j ∧
    (call region Prod.fst sample (z,i,j)).1.1 < 4 ∧ (call region Prod.fst sample (z,i,j)).2 ≤ _
  exact ⟨eq,by rw [eq]; exact Nat.mod_lt _ (by decide : 0 < 4),by omega⟩

theorem tests (region : Formula Bit r) : ∃ C : ℕ, ∀ {k} {s : Source k} {t f S},
    Registered s t f → Installed s f r S →
    Pure.Tests s (menu s t f) S (gate region) (C*(t+1)) := by
  obtain ⟨A,h⟩ := call_spec region position screen
  obtain ⟨B,v⟩ := probe_bound
  refine ⟨B*24+A,?_⟩
  intro k s t f S file lookup z ok i hi u l _ x
  obtain ⟨eq,cost⟩ := h (z,l,u,i,x)
  simp only [position,lookup z ok i hi,screen,argument] at eq cost
  have charge := v (file.ready i hi) l x
  have b := access_le (seen s f i).1
  rw [file.days i hi] at b
  have pay := cost.trans (Nat.add_le_add_right (charge.trans (Nat.mul_le_mul_left _ b)) _)
  refine ⟨?_,?_⟩
  · change (call region position screen (z,l,u,i,x)).1 = true ↔ accepts (seen s f i) l x
    rw [eq,probe_exact]
  change (call region position screen (z,l,u,i,x)).2 ≤ _
  rw [Nat.add_mul,Nat.mul_assoc B,Nat.mul_succ A]
  have H : B*(24*t+1) ≤ B*(24*(t+1)) := Nat.mul_le_mul_left B (by omega)
  omega

end GMP.Near.Replay
