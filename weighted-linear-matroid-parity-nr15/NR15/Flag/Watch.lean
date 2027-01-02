import NR15.Flag.LookAhead
import NR53.ScanIds
import NR53.PaidSplit
import NR53.FixedLogic

/-! T1 and T2 executable tests. Only stored memberships, not the
comparison witness of the numerical snapshot, occur in the input.
The old selection can survive many rounds of partial observation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Watch
open NR53 Snapshot Tail Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {r p e f q : ℕ}

def decode (p : ℕ) (x : Mem Bool) : Selection p := univ.filter (fun i => x i.val)

theorem cardinal (p : ℕ) (x : Mem Bool) : (enumerate x p).1 = (decode p x).card := by
  let z := enumerate x p
  have h : Lists x p z := enumerate_spec x p
  let g : Fin z.1 → ↥(decode p x) := fun i =>
    ⟨⟨z.2 i.val,(h.valid i.val i.isLt).1⟩,
      mem_filter.mpr ⟨mem_univ _,(h.valid i.val i.isLt).2⟩⟩
  have b : Function.Bijective g := by
    refine ⟨fun i j v => Fin.ext (h.inject _ i.isLt _ j.isLt
      (congrArg (fun a => a.val.val) v)),fun j => ?_⟩
    obtain ⟨i,u,v⟩ := h.all _ j.val.isLt (mem_filter.mp j.property).2
    exact ⟨⟨i,u⟩,Subtype.ext (Fin.ext v)⟩
  have c := Fintype.card_congr (Equiv.ofBijective g b)
  simpa only [Fintype.card_fin,Fintype.card_coe] using c

abbrev Bits := Mem Bool
abbrev Request := (ℕ × ℕ) × Bits × Bits × Bits × Bits
def X (r : Request) := decode r.1.1 r.2.1
def Y (r : Request) := decode r.1.1 r.2.2.1
def Z (r : Request) := decode r.1.1 r.2.2.2.1
def early (r : Request) := decode r.1.1 r.2.2.2.2
def E (r : Request) := changed (X r) (early r)

def diff (r : Request) (j : ℕ) := r.2.1 j ^^ r.2.2.1 j
def unmatched (r : Request) (j : ℕ) := r.2.2.1 j ^^ r.2.2.2.1 j
def offer (r : Request) (j : ℕ) := diff r j && unmatched r j
def expose (r : Request) (j : ℕ) := r.2.1 j ^^ r.2.2.2.2 j
def mark (r : Request) (j : ℕ) := expose r j && unmatched r j
def select (r : Request) (j : ℕ) := if expose r j then r.2.2.1 j else r.2.2.2.1 j

def fresh (r : Request) := tab false r.1.1 (select r)
def updates (r : Request) := enumerate (mark r) r.1.1
def potential (r : Request) := (enumerate (offer r) r.1.1).1
def touched (r : Request) := enumerate (diff r) r.1.1

def test (f a b : ℕ) := decide (b ≤ f * max 1 a)
def good (r : Request) := test r.1.2 (updates r).1 (potential r)
abbrev Reply := Bits × Ids × Ids × ℕ × Bool
def run (r : Request) : Reply := (fresh r,touched r,updates r,potential r,good r)

variable {a : Request}

theorem xor_bits (u v : Bool) : (u ^^ v) = true ↔
    u = true ∧ ¬ v = true ∨ v = true ∧ ¬ u = true := by
  cases u <;> cases v <;> decide

theorem exposed (a : Request) (i : Fin a.1.1) :
    expose a i.val = true ↔ i ∈ E a := by
  simp only [expose,E,X,early,decode,changed,xor_bits,mem_union,mem_sdiff,mem_filter,mem_univ,true_and]
theorem fresh_eq (a : Request) :
    decode a.1.1 (fresh a) = align (Y a) (Z a) (E a) := by
  ext i
  simp only [decode,fresh,mem_filter,mem_univ,true_and,align,mem_union,mem_inter,mem_sdiff,Y,Z]
  by_cases h : i ∈ E a <;> simp [select,exposed,h]


theorem touched_eq (a : Request) :
    (touched a).1 = distance (X a) (Y a) := by
  rw [touched,cardinal,← changed_card]
  congr 1
  ext
  simp only [decode,diff,X,Y,changed,mem_union,mem_sdiff,mem_filter,mem_univ,true_and,xor_bits]

theorem potential_eq (a : Request) :
    potential a = #(candidates (X a) (Y a) (Z a)) := by
  rw [potential,cardinal]
  congr 1
  ext
  simp only [decode,offer,diff,unmatched,X,Y,Z,candidates,changed,mem_union,mem_inter,
    mem_sdiff,mem_filter,mem_univ,true_and,Bool.and_eq_true,xor_bits]

theorem changes (a : Request) :
    decode a.1.1 (mark a) = changed (Z a) (align (Y a) (Z a) (E a)) := by
  ext i
  simp only [decode,mark,unmatched,Bool.and_eq_true,exposed,Y,Z,changed,align,
    mem_union,mem_inter,mem_sdiff,mem_filter,mem_univ,true_and,xor_bits]
  tauto

theorem updates_eq (a : Request) :
    (updates a).1 = seen (Z a) (Y a) (E a) := by
  rw [updates,cardinal,changes,changed_card,seen]

theorem accepted (a : Request) :
    good a = true ↔ Guard a.1.2 (X a) (Y a) (Z a) (E a) := by
  rw [good,test,decide_eq_true_eq,potential_eq,updates_eq]
  rfl

theorem all (a : Request) (u : early a = Y a) (l : 0 < a.1.2) : good a = true := by
  rw [accepted,E,u]
  exact Guard.full l _ _ _

theorem margin (a : Request) (h : Y a ∩ E a = early a ∩ E a) :
    (updates a).1 = #(candidates (X a) (early a) (Z a)) := by
  rw [updates_eq,seen,visible _ _ _ _ h,full_candidates,E]

theorem no_extra (a : Request) (h : Y a ∩ E a = early a ∩ E a) :
    (decode a.1.1 (fresh a)) = align (early a) (Z a) (E a) :=
  (fresh_eq a).trans (visible _ _ _ _ h)


variable {A : Mat F r a.1.1} {c : Fin a.1.1 → ℤ}
  {U V : Snapshot r a.1.1 e} {J : Selection a.1.1} {b : Counts}
  {s l k : ℕ}

def increment (a : Request) : Counts :=
  ⟨0,0,(decode a.1.1 (fresh a) \ Z a).card,(Z a \ decode a.1.1 (fresh a)).card,0⟩

theorem advance
    (pre : History A c a.1.2 q U J V (X a) b s l k)
    (marks : V.marks = Z a)
    (agree : Y a ∩ E a = V.chosen ∩ E a) (ok : good a = true) :
    History A c a.1.2 q U J {V with marks := decode a.1.1 (fresh a)} (Y a)
      (b.append (increment a)) (s+1) l (k+(touched a).1) := by
  rw [increment,touched_eq,fresh_eq,visible _ _ _ _ agree,← marks]
  apply History.watch pre _ _ agree
  rw [marks]
  exact (accepted a).mp ok

theorem observes (marks : V.marks = Z a)
    (agree : Y a ∩ E a = V.chosen ∩ E a) :
    Observe V.chosen V.marks (decode a.1.1 (fresh a)) := by
  rw [fresh_eq,visible _ _ _ _ agree,marks]
  exact observe_align ..


theorem fixed_check : Fixed F (fun a : (ℕ × ℕ) × ℕ => test a.1.1 a.1.2 a.2) := by
  have w := Fixed.var (F:=F) (X:=(ℕ × ℕ) × ℕ)
  have m := ((Fixed.num 1).atMost w.fst.snd).by_test w.fst.snd (.num 1)
  exact (w.snd.atMost (w.fst.fst.times m)).congr (fun a => by rw [test,max_def])

theorem paid (x : I → Request) :
    Paid F x (fun i => run (x i)) (fun i => (x i).1.1+(1:ℝ)) := by
  let t := fun i => (x i).1.1+(1:ℝ)
  have h : Budget t := by intro i; simp [t]
  have b : ∀ i, ((x i).1.1:ℝ) ≤ t i := by intro i; simp [t]
  have f := (Fixed.var (F:=F) (X:=Request)).fst
  have v := Fixed.var (F:=F) (X:=Request × ℕ)
  have d := v.fst.snd
  have u := d.fst.get v.snd
  have y := d.snd.fst.get v.snd
  have g := y.xor (d.snd.snd.fst.get v.snd)
  have e := u.xor (d.snd.snd.snd.get v.snd)
  have a := f.fst.payTab (.bit false) (e.branch y (d.snd.snd.fst.get v.snd)) x h b
  have o := f.fst.enumerate (u.xor y) x h b
  have w := f.fst.enumerate (e.both g) x h b
  have r := (f.fst.enumerate ((u.xor y).both g) x h b).fst
  have check := ((((f.snd.paid x h).pair w.fst).pair r).seq (fixed_check.paid _ h))
  exact a.pair (o.pair (w.pair (r.pair check)))

end NR15.Flag.Watch

