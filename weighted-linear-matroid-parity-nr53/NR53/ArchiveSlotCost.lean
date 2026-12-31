import NR53.ArchiveLayout
import NR53.ArchiveLocator
import NR53.PaidSplit

/-! Both binary searches fit a logarithmic reserve computed from the actual length of the copied arrays, uniformly in the queried address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]
variable {q : Times} {d : Deltas F} {c e : Region}
  {q₀ : Times} {d₀ : Deltas F} {z : Mem (Data F)} {g : Pile F}

section
variable {a a' : Rows F} {p : Path F} {v : Entry F} {g₀ g' : Pile F}
  {z' : Mem (Data F)} {θ θ' : Bool}
variable {G G' Z Z' G₀ : Mem (Pile F)} {r₀ : Mem Bool}
variable {w : Plan F} {s : Book F} {r₁ : Mem Bool}
open Phys.Uncut
variable {x y : Cabinet F}
variable {b : Bases F} {l₀ : Paths F} {y₀ : Board F}

structure FitsBoard (y : Board F) : Prop where
  outer : ∀ i, (trail y i).1 ≤ y.1.2
  inner : ∀ i k v m, part (trail y i) k = some (v,m) → v.2.2.2.2 ≤ y.1.2

theorem noTrail (h : ¬i < n) : (trail (sealedBoard n σ s b l₀ Z) i).1 = 0 := by
  rw [trail,label_eq,labels,tab,ite_eq_right h]
  rfl

theorem board_limit (u : Catalogue n z σ r₀ s G₀ G) (b : Bases F) (Z : Mem (Pile F)) :
    FitsBoard (sealedBoard n σ s b (paths n s) Z) := by
  constructor
  · intro i
    by_cases e : i < n
    · have r := ((joined (noPath F) s.2.2 n).2.2 i e).1
      rw [trail,label_eq,labels,tab_in _ _ e]
      change ((paths n s).2 i).2 ≤ total n σ s b (paths n s)
      exact (Nat.le_add_left _ _).trans (r.trans (Nat.le_add_left _ _))
    rw [noTrail e];exact Nat.zero_le _
  intro i k v m l
  by_cases e : i < n
  · rw [trail_eq _ _ _ _ _ e (u i e).sorted] at l
    have d := (u i e).trace k
    rw [l,Describes] at d
    exact (d.1.bound i).2.trans (show s.2.1.2.1 ≤ total n σ s b (paths n s) by
      unfold total size;omega)
  rw [part_zero (noTrail e)] at l
  cases l

end

/-! Scalar decoding in flat storage. Only the coefficient lookup performs bisection. -/
section
variable {A : X → Rows F} {V : X → Entry F} {K J : X → ℕ}

def withRank (a : Rows F) (i : ℕ) (v : Entry F) (k j : ℕ) :=
  assemble v.1 i v.2.1 (offset v.2.2.1 a.1) k (decode (offset v.2.2.2 a.2) k j)

theorem fixed_withRank {L : X → ℕ} (a : Fixed F A) (i : Fixed F L) (v : Fixed F V)
    (k : Fixed F K) (j : Fixed F J) :
    Fixed F (fun x => withRank (A x) (L x) (V x) (K x) (J x)) := by
  have o := v.snd.snd.fst.fst
  have u := a.fst.snd.get (o.inc k)
  have y := (a.fst.snd.get (o.inc (.num 0))).fst
  have b := fixed_longer v.fst.fst y
  have r := b.inc (u.fst.dec y)
  have d := a.snd.snd.get (v.snd.snd.snd.fst.inc (j.dec (.num 1)))
  have p := Fixed.by_test (j.eq (.num 0)) ((Fixed.lit (F:=F) 0).pair (.lit 0))
    ((Fixed.by_test (d.fst.eq k) d.snd.fst (.lit 0)).pair d.snd.snd)
  have t := Fixed.by_test (k.eq (.num 0)) (fixed_longer v.fst.fst u.fst)
    (u.fst.dec (a.fst.snd.get (o.inc (k.dec (.num 1)))).fst)
  exact t.pair (v.snd.fst.pair (p.fst.pair (u.snd.pair
    (fixed_increase v.fst.snd i v.snd.fst r p.snd))))

abbrev Query (F : Type) := Rows F × ℕ × Entry F × ℕ

theorem pay_select (x : I → Query F) (h : Budget T)
    (r : ∀ i, (logFactor (x i).2.2.1.2.2.2.2:ℝ) ≤ T i) :
    Paid F x (fun i => select (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2) T := by
  have a := Fixed.var (F:=F) (X:=Query F)
  have y := Fixed.var (F:=F) (X:=Query F × ℕ)
  have t := pay_cut (p:=fun w : Query F => past (offset w.2.2.1.2.2.2 w.1.2) w.2.2.2)
    x a.snd.snd.fst.snd.snd.snd.snd
    (y.fst.snd.snd.snd.lt (y.fst.fst.snd.snd.get (y.fst.snd.snd.fst.snd.snd.snd.fst.inc y.snd)).fst)
  exact (Paid.input.pair (t.mono r)).thenFixed (fixed_withRank y.fst.fst y.fst.snd.fst
    y.fst.snd.snd.fst y.fst.snd.snd.snd y.snd) h

end

/-! Compute the relative segment position and test its lower endpoint before deciding whether to inspect coefficient records. -/
section
variable {a a' : Rows F} {p : Path F} {v : Entry F} {g₀ g' : Pile F}
  {z' : Mem (Data F)} {θ θ' : Bool}
variable {G G' Z Z' G₀ : Mem (Pile F)} {r₀ : Mem Bool}
variable {w : Plan F} {s : Book F} {r₁ : Mem Bool}
open Phys.Uncut
variable {x y : Cabinet F}
variable {b : Bases F} {l₀ : Paths F} {y₀ : Board F}

abbrev Call (F : Type) := (Board F × ℕ) × ℕ
def findAt (x : Call F) := locate (trail x.1.1 x.1.2) x.2
abbrev hit (x : Call F) (j : ℕ) :=
  let p := trail x.1.1 x.1.2
  j < p.1 ∧ (p.2 j).1 ≤ x.2

def request (x : Call F) (j : ℕ) : Query F :=
  let a := (trail x.1.1 x.1.2).2 j
  (x.1.1.2.1,x.1.2,a.2.2,x.2-a.1)

theorem at_hit (x : Call F) (u : hit x (findAt x)) :
    part (trail x.1.1 x.1.2) x.2 =
      some ((request x (findAt x)).2.2.1,(request x (findAt x)).2.2.2) := by
  exact ite_eq_left u

theorem pay_find (x : I → Call F) (r : ∀ i, FitsBoard (x i).1.1) :
    Paid F x (fun i => findAt (x i)) (fun i => (logFactor (x i).1.1.1.2:ℝ)) := by
  have u := Fixed.var (F:=F) (X:=Call F)
  have y := Fixed.var (F:=F) (X:=Call F × ℕ)
  have h := (u.fst.fst.snd.snd.snd.snd.get u.fst.snd).snd.fst
  have w := y.fst.fst.fst.snd.snd.fst.snd.get ((y.fst.seq h).fst.inc y.snd)
  have a := pay_cut (p:=fun k : Call F => beyond (trail k.1.1 k.1.2) k.2) x h.snd
    (y.fst.snd.lt w.snd.fst)
  exact a.mono fun i => Nat.cast_le.mpr (logFactor_mono ((r i).outer _))

theorem fixed_hit : Fixed F (fun y : Call F × ℕ => decide (hit y.1 y.2)) := by
  have y := Fixed.var (F:=F) (X:=Call F × ℕ)
  have b := y.fst.fst.fst.snd.snd
  have h := (b.snd.snd.get y.fst.fst.snd).snd.fst
  have v := b.fst.snd.get (h.fst.inc y.snd)
  exact ((y.snd.lt h.snd).both (v.fst.atMost y.fst.snd)).congr (fun x => by
    apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_iff];simp [hit,trail,label,offset])

theorem fixed_request : Fixed F (fun y : Call F × ℕ => request y.1 y.2) := by
  have y := Fixed.var (F:=F) (X:=Call F × ℕ)
  have b := y.fst.fst.fst.snd.snd
  have h := (b.snd.snd.get y.fst.fst.snd).snd.fst
  have v := b.fst.snd.get (h.fst.inc y.snd)
  exact y.fst.fst.fst.snd.fst.pair (y.fst.fst.snd.pair (v.snd.snd.pair (y.fst.snd.dec v.fst)))

/-! On success the coefficient row is read by binary search. Failure charges only the lookup of a saved initial slot. -/
theorem fixed_clear {f : X → ℕ} (u : Fixed F f) :
    Fixed F (fun x => clear F (f x)) := by
  have z := Fixed.num (X:=X) (F:=F) 0
  exact z.pair (z.pair ((Fixed.lit 0).pair (u.pair (z.pair (z.pair (.lit 0))))))

theorem fixed_original :
    Fixed F (fun x : Call F => original x.1.1 x.1.2 x.2) := by
  have u := Fixed.var (F:=F) (X:=Call F)
  have y := u.fst.fst.snd.snd.snd
  have r := (y.snd.get u.fst.snd).snd.snd
  exact Fixed.by_test (u.snd.lt r.snd) (y.fst.get (r.fst.inc u.snd)) (fixed_clear u.fst.fst.fst.snd)

def toll (y : Board F) := logFactor y.1.2
theorem toll_pos (y : Board F) : 1 ≤ toll y := logFactor_pos _

theorem pay_slot (x : I → Call F) (r : ∀ i, FitsBoard (x i).1.1) :
    Paid F x (fun i => slot (x i).1.1 (x i).1.2 (x i).2)
      (fun i => (toll (x i).1.1:ℝ)) := by
  let t := fun i => (toll (x i).1.1:ℝ)
  have b : Budget t := Budget.of_nat (fun _ => toll_pos _)
  have v := Paid.input.pair (pay_find x r)
  let H := fun i => hit (x i) (findAt (x i))
  refine Paid.test (p:=H) b (v.thenFixed fixed_hit b) ?_ ?_
  · let f := fun i : {i // H i} => i.val
    have w := (v.thenFixed fixed_request b).pull f
    refine (w.seq (pay_select _ (b.pull f) ?_)).congr ?_
    · exact fun i => Nat.cast_le.mpr (logFactor_mono
        ((r _).inner _ _ _ _ (at_hit _ i.property)))
    intro i
    rw [slot,at_hit _ i.property];rfl
  · refine (fixed_original.paid _ (b.pull (fun i : {i // ¬ H i} => i.val))).congr ?_
    intro i
    have e : part (trail (x i).1.1 (x i).1.2) (x i).2 = none := ite_eq_right i.property
    rw [slot,e]

end

end NR53.Front.Archive
