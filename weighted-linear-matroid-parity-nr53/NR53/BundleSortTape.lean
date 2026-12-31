import NR53.RankCostBudget
import NR53.RankEditSeed
import NR53.Buckets

/-! A compact edit log is built by two scalar writes per insertion. The unused suffix is the default. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {H n i j l k m : ℕ} {α : I → X}
  {S U : Finset ℕ} {A B : Finset (Fin n)} {x y : Fin n}
  {ρ : Fin n → ℕ} {σ : Fin n → Bool} {t : Book} {ds : List Edit}
  {r : Mem ℕ} {p : Mem Bool}

abbrev Entries := ℕ × Mem Edit

def emptyEntries : Entries := (0,fun _ => ((false,0),false,false,0))
def pushEntry (v : Entries) (d : Edit) : Entries := (v.1+1,store v.2 v.1 d)
def entries (ds : List Edit) : Entries := (ds.length,atEdit ds)

theorem empty_entries : emptyEntries = entries [] := by
  apply Prod.ext rfl
  funext j
  simp [emptyEntries]

theorem pushed (ds : List Edit) (d : Edit) :
    pushEntry (entries ds) d = entries (ds ++ [d]) := by
  apply Prod.ext (by simp [entries,pushEntry])
  funext j
  simp only [pushEntry,entries,store,atEdit,List.length_append,List.length_singleton]
  rcases lt_trichotomy j ds.length with h|rfl|h
  · simp [h.ne,h,Nat.lt_succ_of_lt h,List.getElem_append_left]
  · simp
  simp [h.ne',h.not_gt,Nat.not_lt_of_ge (Nat.succ_le_of_lt h)]

def pushAxis (m i : ℕ) (v : Entries) :=
  if i = 0 then v else pushEntry v ((true,i-1),decide (i-1 < m),false,0)

def byRank (m : ℕ) (z : Mem ℕ) := scan emptyEntries (fun j => pushAxis m (z j))
def script (n m : ℕ) (p : Mem Bool) (r : Mem ℕ) :=
  byRank m (bucket r p n) n

/-! The bucket lookup and conditional appends together cost linear time, with all unused ranks checked. -/
abbrev Seed := (ℕ × ℕ) × Mem Bool × Mem ℕ
def toScript (a : Seed) := (a.1.1,script a.1.1 a.1.2 a.2.1 a.2.2)
def sortFee (a : Seed) := a.1.1 + 1

theorem fixed_entries : Fixed F (fun _ : X => emptyEntries) := by
  have u := Fixed.num (X:=X) (F:=F) 0
  have v := Fixed.bit (X:=X) (F:=F) false
  exact u.pair ((v.pair u).pair (v.pair (v.pair u))).empty

theorem fixed_push {a b : X → ℕ} {v : X → Entries}
    (ha : Fixed F a) (hb : Fixed F b) (hv : Fixed F v) :
    Fixed F (fun i => pushAxis (a i) (b i) (v i)) := by
  have p := hb.dec (.num 1)
  have d := ((Fixed.bit true).pair p).pair ((p.lt ha).pair ((Fixed.bit false).pair (.num 0)))
  exact Fixed.by_test (hb.eq (.num 0)) hv
    ((hv.fst.inc (.num 1)).pair (hv.snd.put hv.fst d))

theorem paid_toScript (F : Type) [Field F] [DecidableEq F] :
    Paid F id toScript (fun x => (sortFee x:ℝ)) := by
  let T := fun a : Seed => (sortFee a:ℝ)
  have h : Budget T := fun _ => by simp [T,sortFee]
  have l (a : Seed) : (a.1.1:ℝ) ≤ T a := by simp [T,sortFee]
  have a := Fixed.var (F:=F) (X:=Seed)
  have v := Fixed.var (F:=F) (X:=Seed × ℕ)
  have p := a.fst.fst.bucket (v.fst.snd.snd.get v.snd) (v.fst.snd.fst.get v.snd) id h l
  let Y := (ℕ × ℕ) × Mem ℕ
  have w := Fixed.var (F:=F) (X:=(Y × ℕ) × Entries)
  have q := (a.fst.paid id h).pair p
  refine (a.fst.fst.paid id h).pair (q.seq ?_)
  exact (Fixed.var (X:=Y) (F:=F)).fst.fst.payScan fixed_entries
    (fixed_push w.fst.fst.fst.snd (w.fst.fst.snd.get w.fst.snd) w.snd) _ h l

end NR53.OrderTree.Log
