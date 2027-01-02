import NR53.ArchivePublish
import NR53.FrameRunThin

/-! A previous postorder refill supplies a compact directory. After projection every old contact handle has the same scalar description. The first round uses the empty directory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive.Wide
open Finset Phys.Uncut Branched.Refill.Fast
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
variable {i j k l n t σ : ℕ} {G G₀ Z : Mem (Pile F)}

abbrev Seed (F : Type) := Frozen.Parts F

def capacity (x : Seed F) := x.2.2.1

def datum (w r : ℕ) : Data F :=
  ((w,r),fun _ => 0,fun _ _ => 0,fun _ => 0)

def recordAt (y : Frozen.Bank F) (r i k : ℕ) :=
  (Frozen.stack (fun _ => datum y.1.1 r) y i).2.2 k

structure Old (x : Seed F) (n : ℕ) (G₀ : Mem (Pile F)) : Prop where
  stable : ∀ t, capacity x ≤ t → (Frozen.schema F).copy t x.1.1 = x.1.1
  limit : x.1.1.1.2 ≤ capacity x
  reads : ∀ i < n, ∀ k, recordAt x.1.1 x.2.1.1.2 i k = (G₀ i).2.2 k

theorem stable_bank (a : Cache F) (w : Frozen.extent a ≤ t) :
    (Frozen.schema F).copy t (Frozen.bank a) = Frozen.bank a := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    change (if i < t then (Frozen.bank a).2.1 i else _) = _
    split
    · rfl
    next hi =>
      have z : ¬i < a.1.1.1.width*(a.1.1.2.1.1+1) :=
        fun p => hi (p.trans_le ((Nat.le_add_right _ _).trans w))
      simp only [Frozen.bank,Flat.image,tab,ite_eq_right z]
      rfl
  funext i
  change (if i < t then (Frozen.bank a).2.2 i else _) = _
  split
  · rfl
  next hi =>
    have z : ¬i < a.1.1.1.count := fun p => hi ((Frozen.row_lt a p).trans_le w)
    simp only [Frozen.bank,tab,ite_eq_right z]
    rfl

theorem constant_refs (a : Cache F) :
    Frozen.skim (Frozen.refs a) = fun _ => datum a.1.1.1.width a.1.1.1.rows := by
  rw [← Frozen.projected_refs]
  funext i
  simp only [borrow,Frozen.projected,tab]
  split_ifs <;> rfl

theorem projected_old {x : Branched.Refill.File F} {v : Ranges} (g : Good x v) (n : ℕ) :
    Old (Frozen.projected (cache x v)) n (fun i => thinPile (x.towers i)) := by
  have r (k) (e : k ≤ v.1.1) : k ≤ Postorder.Split.cut v.1 k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le e)).trans_lt
        (g.partition.step _ e))
  refine ⟨fun t h => stable_bank _ h,?_,?_⟩
  · have a := r _ le_rfl
    rw [g.partition.last] at a
    exact a.trans (Nat.le_add_left _ _)
  intro i _ k
  let a := cache x v
  change (Frozen.stack (fun _ => datum a.1.1.1.width a.1.1.1.rows) (Frozen.bank a) i).2.2 k = _
  have y : Frozen.locked a = Frozen.bank a := stable_bank a le_rfl
  rw [← y,← constant_refs,Frozen.thin_stack]
  exact congrArg (fun f : Mem (Pile F) => (thinPile (f i)).2.2 k)
    ((Frozen.stack_eq g).trans g.pile_eq)

/-! The old-stack fallback consists of one boundary search, followed by scalar arithmetic and one fixed-shape frame. -/
theorem fixed_datum {w r : X → ℕ} (a : Fixed F w) (b : Fixed F r) :
    Fixed F (fun x => datum (F:=F) (w x) (r x)) :=
  (a.pair b).pair ((Fixed.num 0).empty.pair ((Fixed.lit 0).empty.empty.pair (Fixed.lit 0).empty))

abbrev OldCall (F : Type) := Frozen.Call F × ℕ

def probe (x : OldCall F) (k : ℕ) : FrameAt F :=
  let y := x.1.1.1
  let i := x.1.1.2
  let j := x.1.2
  if i < y.1.1 then Frozen.fetch (fun _ => datum y.1.1 x.2) y i j k
    else missing F

theorem fixed_probe : Fixed F (fun p : OldCall F × ℕ => probe p.1 p.2) := by
  have a := Fixed.var (F:=F) (X:=OldCall F × ℕ)
  have u := a.fst.fst
  have y := u.fst.fst
  have i := u.fst.snd
  have k := a.snd
  have t := Frozen.fixed_cell y k i
  have o := Frozen.fixed_origin y i u.snd k
  have b := Frozen.fixed_prior y i o t
  have d := Frozen.fixed_coeff t o
  have g := b.snd.snd
  have w := g.fst.pair (g.snd.fst.pair (g.snd.snd.add d))
  have m := (blank_cost (F:=F) (X:=OldCall F × ℕ)).snd.snd.get (.num 0)
  have r := b.snd.fst.snd.pair (b.fst.fst.pair (d.pair ((fixed_datum y.fst.fst a.fst.snd).pair w)))
  exact (i.lt y.fst.fst).by_test ((k.lt y.fst.snd).by_test r m) m

theorem pay_previous (x : I → OldCall F) :
    Paid F x (fun j => recordAt (x j).1.1.1 (x j).2 (x j).1.1.2 (x j).1.2)
      (fun j => (Frozen.unit (x j).1.1.1:ℝ)) := by
  have u := Paid.input (F:=F) (a:=x) (T:=fun j => (Frozen.unit (x j).1.1.1:ℝ))
  have p := u.fst.seq (Frozen.pay_which _)
  refine ((u.pair p).thenFixed fixed_probe (Budget.of_nat (fun _ => Frozen.unit_pos _))).congr ?_
  intro j
  simp only [probe,recordAt,Frozen.stack]
  split <;> rfl

/-! Use two flat directories in one read-only view. A missing new segment is dispatched to the frozen postorder index. The padded region has no axis entries and charges exactly the size of the old strict copy. -/
abbrev Job (F : Type) := TableArg F × Seed F
abbrev Twin (F : Type) := Board F × Frozen.Bank F × ℕ

def twinSeal (F : Type) [Field F] : Scope.Seal F (Twin F) :=
  .pair (schema F) (.pair (Frozen.schema F) (.one (.nat 0)))

def emptyBase (x : Seed F) : Bases F :=
  ((capacity x,fun _ => missing F),fun _ => (0,0))

def newNeed (x : TableArg F) :=
  x.1.1 + x.1.2 + size x.2.1.1 + volume x.1.1 x.2.1.1.2.2

def cells (x : Job F) := newNeed x.1 + capacity x.2

def packing (x : Job F) : Prep F :=
  (x.1.1,x.1.2.1,emptyBase x.2,paths x.1.1.1 x.1.2.1.1,x.1.2.2.2)

def merge (p : SourceTable (Board F) (Data F)) (x : Seed F) :
    SourceTable (Twin F) (Data F) :=
  (((p.1.1,x.1.1,x.2.1.1.2),p.1.2),p.2)

def tableAt (x : Job F) := merge (submit (packing x)) x.2

def saved (x : Job F) :=
  (twinSeal F).copy (tableAt x).2.2.1 (tableAt x).1.1

def viewFrame (z : Mem (Data F)) (y : Twin F) (i k : ℕ) : FrameAt F :=
  if i < y.1.1.1 then
    if (slot y.1 i k).2.2.2.1 < y.1.1.2 then load z (slot y.1 i k)
    else recordAt y.2.1 y.2.2 i k
  else missing F

def lookup (z : Mem (Data F)) (y : Twin F) (i : ℕ) : Pile F :=
  ((label y.1 i).1.1,(label y.1 i).1.2,viewFrame z y i)

theorem cells_eq (x : Job F) : extent (packing x) = cells x := by
  simp only [extent,packing,total,paths_count,emptyBase,cells,newNeed]
  omega

theorem population (x : Job F) : (tableAt x).2.2.1 = cells x := cells_eq x
theorem period (x : Job F) : (tableAt x).2.2.2 = logFactor (cells x) :=
  congrArg logFactor (cells_eq x)

theorem static_eq (x : Job F) (a : Old x.2 x.1.1.1 x.1.2.2.1) :
    (saved x).2.1 = x.2.1.1 := by
  exact a.stable (tableAt x).2.2.1 (by rw [population,cells];exact Nat.le_add_left _ _)

theorem fit_saved (x : Job F) {r : Mem Bool} (h : Safe x.1 r G) :
    FitsBoard (saved x).1 :=
  board_limit h.1 (emptyBase x.2) x.1.2.2.2

theorem rate_saved (x : Job F) (a : Old x.2 x.1.1.1 x.1.2.2.1) :
    Frozen.unit (saved x).2.1 ≤ toll (saved x).1 := by
  rw [static_eq x a]
  exact logFactor_mono (a.limit.trans (by
    change capacity x.2 ≤ extent (packing x)
    rw [cells_eq,cells];exact Nat.le_add_left _ _))

end NR53.Front.Archive.Wide
