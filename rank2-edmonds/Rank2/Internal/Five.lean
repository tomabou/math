import Rank2.Internal.LevelScan

/-! Convert bounded support certificates to ordinary witness points
and directly solve the at-most-four vertex case. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Docket
open Frag

variable {K : Type} [Field K] [DecidableEq K] {m d h w : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {need : Bool} {o : Fin m}
    {v : PrimeReply m K} {P : Polynomial ℕ} {q : PrimeSolver d m}

def pad (o : Fin m) (r : Fin 5) : Fin m :=
  if h : r.val < m then ⟨r.val,h⟩ else o

theorem pad_covers (o : Fin m) (hm : m < 5) : Bundle.Covers (pad o) (Support.all m) := by
  intro i
  exact ⟨fun _ => ⟨⟨i.val,by omega⟩,by simp [pad]⟩,fun _ => rfl⟩

def tiny (hd : 6 ≤ d) (o : Fin m) : RawSolver d m :=
  .seq (openF d m) (.cond (detect .arg (fun i => .addr (pad o i)) hd)
    (give .arg (fun i => .addr (pad o i)) hd) (noWitness m))

def tinyW (m : ℕ) :=
  Prepared.prepW m + (Read.detectW 5 42 + (1+(Read.produceW m 5 42+(1+m*3))))
def tinyH (h : ℕ) := max h (max (Read.detectH 5 h) (max (Read.produceH 5 h) 2))

theorem tiny_ok (hi : Admissible g h z a C b) (o : Fin m) (hd : 6 ≤ d) (hm : m < 5) :
    Yields g (tiny hd o) (normalized z a C b) (RightAnswer need a C b) (tinyW m) (tinyH h) := by
  have hv := valid hi.low hi.bound hi.symbols
  have hs : Addresses g (fun i => .addr (pad o i)) (data z a C b) (pad o) :=
    fun i => (Cost.addr g (data z a C b) (pad o i)).weaken (by decide) le_rfl
  have hc := pad_covers o hm
  exact Yields.seq (open_ok hi.low hi.bound) (Yields.cond (hv.detect_ok hd hs hc)
    (fun e => (hv.give_ok hd hs hc e).weaken (Nat.le_add_right ..) (le_max_left ..))
    (fun e => (zero_ok g _ (not_not.mp e)).weaken (Nat.le_add_left ..) (le_max_right ..)))

abbrev Result (d m : ℕ) := Both (Docket d m) (PrimeReply m)

def five (d m : ℕ) (i : Fin 5) : SiteAddr (Result d m) m := .atIdx (.seq .snd .snd) i

def answer (need : Bool) (hd : 6 ≤ d) (m : ℕ) : Code (Result d m) (Prediction m) :=
  .cond (.seq .snd .fst) (if need then give .fst (five d m) hd else yes m) (noWitness m)

def answerW (m : ℕ) := 0+(1+(Read.produceW m 5 42+(1+m*3)))
def answerH (h : ℕ) := max 0 (max (Read.produceH 5 h) 2)

theorem answer_ok (hv : Valid g h .arg (data z a C b) z a C b) (hd : 6 ≤ d)
    (he : PrimeAnswer need a C b v) :
    Yields g (answer need hd m) (data z a C b,v) (RightAnswer need a C b)
      (answerW m) (answerH h) := by
  have hl : Valid g h (.fst : Code (Result d m) _) (data z a C b,v) z a C b :=
    ⟨Peek.fst ..,hv.low,hv.inj⟩
  have hr := Peek.snd (A := Docket d m) (B := PrimeReply m) g (data z a C b) v
  have hs : Addresses g (five d m) (data z a C b,v) v.2 := fun i =>
    ((hr.right.cost (h := 0) (fun _ => trivial)).get i).weaken (by decide) le_rfl
  have hc : Bundle.Covers v.2 (included (Set.range v.2)) := fun i => mem_included _ _
  unfold answer answerW answerH
  refine Yields.cond (Tests.make (hr.left.cost (h := 0) trivial) Iff.rfl) ?_ ?_
  · intro e
    rcases he with ⟨hn,_⟩|⟨_,hn,hs'⟩
    · simp [e] at hn
    cases need
    · exact (yes_ok g _ hn).weaken (Nat.le_add_left ..) (le_max_right ..)
    · exact (hl.give_ok hd hs hc (hs' rfl)).weaken (Nat.le_add_right ..) (le_max_left ..)
  · intro e
    rcases he with ⟨_,hn⟩|⟨hn,_⟩
    · exact (zero_ok g _ hn).weaken (Nat.le_add_left ..) (le_max_right ..)
    · exact (e hn).elim

def prime (need : Bool) (hd : 6 ≤ d) (q : PrimeSolver d m) :
    Code (Docket d m) (Prediction m) := .keep (.seq .fst q) (answer need hd m)

def primeW (m w : ℕ) := w+answerW m
def primeH (m d h : ℕ) (P : Polynomial ℕ) :=
  max (P.eval (h+d+m)) (answerH h)

theorem prime_ok (hi : Admissible g h z a C b) (hd : 6 ≤ d)
    (hp : Naji.Prime (Rank2.Prime.Edge (Rect.normal a C b)))
    (hn : NoCenter (Rect.normal a C b)) (hq : PrimeCorrect need q w P) :
    Yields g (prime need hd q) (data z a C b) (RightAnswer need a C b)
      (primeW m w) (primeH m d h P) := by
  obtain ⟨v,hc,hv⟩ := hq K g h z a C b hi hp hn
  have hl := valid hi.low hi.bound hi.symbols
  exact Yields.keep (hc.pull hl.read.left) (answer_ok hl hd hv)

end Rank2.Internal.Cut.Docket
