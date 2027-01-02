import NR53.ThirdOpen
import NR53.BufferedCommit
import NR53.DuelCode

/-! The bounded sweep uses the original roster throughout. Successful
tests extend both panels, advance cursors and write five Boolean entries.
At most one flush per panel occurs every b successful tests. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Third
open Finset UMP.Dictionary.Three UMP.Dictionary.Three.Batch UMP.Root
variable {F : Type} [Field F] [DecidableEq F] {r p : ℕ}
  {A : Mat F r p} {J K : Selection p} {S T : Selection r}
  {m : Bank J S F} {i : ↥J} {j k : New J} {x y : ↥S}
open Buffered
variable {z : Roster} {o : Order J S z} {L H : Buffered.Panel F}

section

abbrev Memory (F : Type) :=
  (Buffered.Panel F × Buffered.Panel F) × (Mem ℕ × Mem ℕ) × ℕ × Answer

abbrev low (q : Memory F) := q.1.1
abbrev high (q : Memory F) := q.1.2
abbrev cursor (q : Memory F) := q.2.1.1
abbrev colors (q : Memory F) := q.2.1.2
abbrev number (q : Memory F) := q.2.2.1
abbrev answer (q : Memory F) := q.2.2.2

def start (r p : ℕ) (a : Answer) (L H : Buffered.Panel F) : Memory F :=
  ((L,H),(heads H r p,tab 0 p id),0,a)

def ask (r p : ℕ) (q : Memory F) (t : ℕ) :=
  test r p (low q) (high q) t (cursor q) (colors q)

def keep (q : Memory F) (d : Duel.Decision) : Memory F :=
  (q.1,(cursor q,d.1),q.2.2)

def write (a : Answer) (i j k x y : ℕ) : Answer :=
  (store (store (store a.1 i false) k true) j true,
   store (store a.2 x false) y false)

def due (b a : ℕ) := decide ((a+1)%b = 0)

def both (r p b : ℕ) (q : Memory F) (t : ℕ) (d : Duel.Decision) :=
  let j := d.2.2.1
  let z := d.2.2.2
  let now := due b (number q)
  (commit (low q) r (r+2*p) (2*t) (2*t+1) j.1 j.2 now,
   commit (high q) r (r+2*p) z.1 z.2 j.1 j.2 now)

def accept (r p b : ℕ) (q : Memory F) (t v : ℕ) (d : Duel.Decision) : Memory F :=
  let m := both r p b q t d
  let j := d.2.2.1
  let z := d.2.2.2
  (m,(heads m.2 r p,d.1),number q+1,write (answer q) v j.1 j.2 z.1 z.2)

def judge (r p b : ℕ) (q : Memory F) (t v : ℕ) (d : Duel.Decision) : Memory F :=
  if d.2.1 then accept r p b q t v d else keep q d

def step (r p b : ℕ) (q : Memory F) (t v : ℕ) : Memory F :=
  if number q < b^2 then judge r p b q t v (Duel.result (ask r p q t)) else q

def loaded (x : Input F) (a : Answer) :=
  start x.rows x.pairs a (initial x a).1 (initial x a).2

def sweep (x : Input F) (a : Answer) (b : ℕ) :=
  scan (loaded x a) (fun t q => step x.rows x.pairs b q t ((roster (x,a)).1.2 t))

def run (x : Input F) (a : Answer) (b : ℕ) :=
  let q := sweep x a b (roster (x,a)).1.1
  (number q,answer q)

omit [Field F] [DecidableEq F] in
theorem add_mark {c : Mem Bool} (g : Greedy.Marks c J) (i : Fin p) :
    Greedy.Marks (store c i.val true) (insert i J) := by
  intro k
  by_cases e : k = i
  · subst k;simp
  rw [store_other _ _ (mt Fin.ext e),g,mem_insert,or_iff_right e]

omit [Field F] [DecidableEq F] in
theorem written {a : Answer} (g : Greedy.Marks a.1 K) (f : Greedy.Marks a.2 T)
    (i : ↥J) (j k : New J) (x y : ↥S) :
    let u := write a i.val.val j.val.val k.val.val x.val.val y.val.val
    Greedy.Marks u.1 (change K i j k) ∧ Greedy.Marks u.2 (drop T x y) := by
  refine ⟨add_mark (add_mark (g.erase _) _) _,?_⟩
  have w := (f.erase x.val).erase y.val
  have z : drop T x y = (T.erase x.val).erase y.val := by ext; simp [drop];tauto
  rw [z]
  exact w

omit [Field F] [DecidableEq F] in
theorem count_due {b n : ℕ} (pos : 0 < b) :
    (if due b n then 0 else 2*(n%b)+2) = 2*((n+1)%b) := by
  have le := Nat.mod_lt n pos
  by_cases h : n%b+1 < b
  · have e : (n+1)%b = n%b+1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
    simp [due,e]; omega
  · have e : (n+1)%b = 0 := by
      rw [← Nat.mod_add_mod,show n%b+1 = b by omega,Nat.mod_self]
    simp [due,e]

end

/-! The sweep state records a shortest path in the original problem,
not just a sequence of successful tests on unrelated numerical panels. -/
section
variable {h : Completed A J S} {b t : ℕ} {q : Memory F}

structure Sized (r p b : ℕ) (q : Memory F) : Prop where
  count : number q ≤ b^2
  nLow : (low q).1 = 2 * (number q % b)
  nHigh : (high q).1 = 2 * (number q % b)
  atTop : cursor q = heads (Third.high q) r p
  known : Faithful r p (Third.high q) (colors q)

theorem Sized.accurate (u : Sized r p b q) (t : ℕ) : Duel.Accurate (ask r p q t) :=
  ⟨fun i e => by
    change cursor q i = lead r (column (high q) i)
    rw [u.atTop];exact heads_eq _ _ e,u.known⟩

theorem Sized.retain (u : Sized r p b q) {d : Duel.Decision}
    (v : Faithful r p (high q) d.1) : Sized r p b (keep q d) :=
  ⟨u.count,u.nLow,u.nHigh,u.atTop,v⟩

theorem Sized.take (u : Sized r p b q) {d : Duel.Decision}
    (pos : 0 < b) (cap : number q < b^2)
    (f : Faithful r p (high q) d.1)
    (l : Lex (high q) r d.2.2.2.1 d.2.2.2.2 d.2.2.1.1 d.2.2.1.2) (t v : ℕ) :
    Sized r p b (accept r p b q t v d) := by
  refine ⟨cap,?_,?_,rfl,f.after l (show p ≤ r+2*p by omega) _⟩
  · change (commit (Third.low q) r (r+2*p) (2*t) (2*t+1) _ _ (due b (number q))).1 =
      2*((number q+1)%b)
    rw [Buffered.count,u.nLow,count_due pos]
  · change (commit (Third.high q) r (r+2*p) _ _ _ _ (due b (number q))).1 =
      2*((number q+1)%b)
    rw [Buffered.count,u.nHigh,count_due pos]

structure Verified (h : Completed A J S) (o : Order J S z) (b t : ℕ) (q : Memory F)
    (m : Bank J S F) (K : Selection p) (T : Selection r) : Prop where
  chain : Series h m K T (number q)
  read : Reads o m T (low q) (high q)
  marks : Greedy.Marks (answer q).1 K
  units : Greedy.Marks (answer q).2 T
  size : Sized r p b q
  past : number q < b^2 → ∀ i, (o.pairs i).val < t → ¬ can m i

def Safe (h : Completed A J S) (o : Order J S z) (b t : ℕ) (q : Memory F) :=
  ∃ m K T, Verified h o b t q m K T

theorem Safe.sized (u : Safe h o b t q) : Sized r p b q := by
  obtain ⟨_,_,_,e⟩ := u
  exact e.size

theorem start_safe {x : Input F} {a : Answer} (h : Valid (x,a)) (l : Len.Floor (x,a) 3)
    (o : Order (pairsAt x a) (unitsAt x a) (roster (x,a))) (b : ℕ) :
    Safe h o b 0 (loaded x a) := by
  refine ⟨_,_,_,⟨Series.begin l,initial_ok h l o,?_,?_,?_,fun _ _ f => by omega⟩⟩
  · intro j;change a.1 j.val = true ↔ _; simp [Input.decode]
  · intro j;change a.2 j.val = true ↔ _; simp [singles]
  · refine ⟨Nat.zero_le _,?_,?_,rfl,?_⟩
    · change 0 = 2*(0%b);simp
    · change 0 = 2*(0%b);simp
    · intro u lu v lv eq
      change tab 0 x.pairs id u = tab 0 x.pairs id v at eq
      simp only [tab_in _ _ lu,tab_in _ _ lv,id_eq] at eq
      subst v; exact Buffered.Same.refl _ _

/-! Preservation of the actual shortest path at one processed
center. No validity statement is required from an arbitrary program input. -/
theorem Verified.judge (u : Verified h o b t q m K T) (pos : 0 < b) (cap : number q < b^2)
    {i : ↥J} (ix : (o.pairs i).val = t) {d : Duel.Decision}
    (ok : Duel.Checks (atCenter o (low q) (high q) i (cursor q) (colors q)) d) :
    Safe h o b (t+1) (Third.judge r p b q t i.val.val d) := by
  subst t
  have eq (v) (same : (o.pairs v).val = (o.pairs i).val) : v = i :=
    o.pairs.injective (Fin.ext same)
  rw [Third.judge]
  split
  next yes =>
    have win := ok.yes yes
    obtain ⟨j,k,x,y,ea,eb,ex,ey,tie,lex⟩ := u.read.winner (h := h) u.chain.bank win
    have s := u.size.take (d := d) pos cap ok.known win.2.2.2 (o.pairs i).val i.val.val
    obtain ⟨w,flag,⟨a,c⟩,l,n⟩ := d
    change a = _ at ea
    change c = _ at eb
    change l = _ at ex
    change n = _ at ey
    subst a c l n
    have wrote := written (a := answer q) u.marks u.units i j k x y
    refine ⟨_,_,_,u.chain.next tie,u.read.update lex (show p ≤ r+2*p by omega) i,
      wrote.1,wrote.2,s,?_⟩
    intro _ v lt active
    have w := stays_closed (m := m) (i := i) (j := j) (k := k) (x := x) (y := y)
      tie v active
    exact u.past cap v (lt_of_le_of_ne (Nat.le_of_lt_succ lt) (mt (eq v) w.2)) w.1
  next no =>
    refine ⟨m,K,T,u.chain,u.read,u.marks,u.units,u.size.retain ok.known,?_⟩
    intro _ v lt active
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with same|earlier
    · have e := eq v same
      subst v
      exact ok.absent no (u.read.eligible active)
    · exact u.past cap v earlier active

theorem Safe.step (u : Safe h o b t q) (pos : 0 < b) (lt : t < z.1.1) :
    Safe h o b (t+1) (Third.step r p b q t (z.1.2 t)) := by
  obtain ⟨m,K,T,v⟩ := u
  rw [Third.step]
  split
  next cap =>
    let i := o.pairs.symm ⟨t,lt⟩
    have e : (o.pairs i).val = t := congrArg Fin.val (o.pairs.apply_symm_apply _)
    have id : z.1.2 t = i.val.val := by simpa only [e] using o.atPair i
    rw [id]
    have k := Duel.answer (v.size.accurate t)
    apply v.judge pos cap e
    unfold atCenter
    rw [e]
    exact k
  next cap => exact ⟨_,_,_,v.chain,v.read,v.marks,v.units,v.size,fun g => (cap g).elim⟩

theorem safe {x : Input F} {a : Answer} (h : Valid (x,a)) (l : Len.Floor (x,a) 3)
    (o : Order (pairsAt x a) (unitsAt x a) (roster (x,a)))
    (pos : 0 < b) (v : t ≤ (roster (x,a)).1.1) :
    Safe h o b t (sweep x a b t) := by
  induction t with
  | zero => exact start_safe h l o _
  | succ t ih => exact (ih (by omega)).step pos v

/-! The exact exit required of a length-three window. It is never
empty if a length-three augmentation existed at the entrance. -/
section

omit [Field F] [DecidableEq F] in
theorem decode_marks {x : Input F} {a : Answer} {K : Selection x.pairs} {T : Selection x.rows}
    (w : Greedy.Marks a.1 K) (v : Greedy.Marks a.2 T) :
    pairsAt x a = K ∧ unitsAt x a = T := by
  constructor
  · ext i; simp [pairsAt,Input.decode,w i]
  · ext i; simp [unitsAt,singles,v i]

theorem result (x : Input F) (a : Answer)
    (h : Valid (x,a)) (l : Len.Floor (x,a) 3)
    (g : Len.Hit (x,a) 3) (pos : 0 < b) :
    let y := run x a b
    Window x.matrix (pairsAt x a) (unitsAt x a) (pairsAt x y.2) (unitsAt x y.2) 3 y.1 ∧
      y.1 ≤ b^2 ∧ (b^2 ≤ y.1 ∨ Len.Floor (x,y.2) 4) := by
  obtain ⟨o⟩ := h.order
  let q := sweep x a b (roster (x,a)).1.1
  obtain ⟨m,K,T,u⟩ := safe h l o pos (le_refl _)
  have stop : number q = b^2 ∨ ∀ i, ¬ can m i := by
    rcases u.size.count.eq_or_lt with eq|lt
    · exact Or.inl eq
    · exact Or.inr fun i => u.past lt i (o.pairs i).isLt
  obtain ⟨win,done⟩ := u.chain.end_block g (pow_pos pos 2) stop
  obtain ⟨first,last⟩ := decode_marks (x := x) (a := answer q) u.marks u.units
  change Window x.matrix (pairsAt x a) (unitsAt x a)
    (pairsAt x (answer q)) (unitsAt x (answer q)) 3 (number q) ∧
      number q ≤ b^2 ∧ (b^2 ≤ number q ∨
      Lower x.matrix (pairsAt x (answer q)) (unitsAt x (answer q)) 4)
  rw [first,last]
  exact ⟨win,u.size.count,done⟩

theorem filled {a : State F} (h : Route.Short a 3) :
    Route.Filled a 3 (run a.1 a.2 (Route.scale a 3)) :=
  result _ _ h.valid h.low h.hit (lt_of_lt_of_le (by decide) h.many)

end

end

end NR53.Ordinary.Third
