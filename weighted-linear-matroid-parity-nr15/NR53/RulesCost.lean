import NR53.Branches
import NR53.PopulationCost
import NR53.WidthCap

/-! Rule selection on arbitrary current singletons. The live mask
is independent of the physical row indices and may shrink after a tie. -/
set_option autoImplicit false
namespace NR53.Forest
open Finset Phase Locations Graph

section
variable {m : ℕ} {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {w : Mem Bool}

abbrev Census := (ℕ × ℕ) × Mem ℕ × Mem ℕ
def tally (r : ℕ) (w : Mem Bool) := totalN r (fun i => if w i then 1 else 0)
def loads (g : Graph) (r : ℕ) (w : Mem Bool) :=
  tab 0 g.1 (fun k =>
    totalN r (fun j => if (w j && decide (g.2.1 j = k)) then 1 else 0))
def census (g : Graph) (r e : ℕ) (w : Mem Bool) : Census :=
  ((g.1,tally r w),loads g r w,degrees g e)
def common (x : Census) := decide (x.1.1 = 1) || decide (4*x.1.1 ≤ x.1.2)
def tieCount (x : Census) (j : ℕ) :=
  if (decide (x.2.2 j ≤ 2) && decide (x.2.2 j = x.2.1 j)) then 1 else 0
def ruleThree (x : Census) :=
  !common x && decide (x.1.1 ≤ 4 * totalN x.1.1 (tieCount x))
def score (x : Census) (q : Bool) (j : ℕ) :=
  if common x then x.2.1 j - x.2.2 j
  else if q then tieCount x j
  else if (decide (x.2.2 j ≤ 2) && decide (x.2.2 j < x.2.1 j)) then 1 else 0
def rates (x : Census) := tab 0 x.1.1 (score x (ruleThree x))
def rules (g : Graph) (r e : ℕ) (w : Mem Bool) :=
  let c := census g r e w
  (ruleThree c,chosen g (rates c))

theorem tally_eq (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S) :
    tally m w = S.card := by
  rw [tally,totalN]
  simp only [v,← sum_filter]
  simp

namespace ForSet
variable (d : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
local notation "x" => census (graph m t) m (Prod.fst t) w
include d v

theorem loads_eq (k : Fin (count t+1)) :
    loads (graph m t) m w k.val = (G.nodes S).load k := by
  rw [loads,Describes.graph_size,tab_in _ _ k.isLt,totalN]
  change _ = (piece G.site k S).card
  rw [piece]
  simp only [graph,← d.seat,Bool.and_eq_true,decide_eq_true_eq,v,Fin.val_inj,← sum_filter]
  simp
  congr 1
  ext
  simp

omit v in
theorem degrees_eq (k : Fin (count t+1)) :
    degrees (graph m t) t.1 k.val = (G.nodes S).deg k := by
  rw [degrees,Describes.graph_size,tab_in _ _ k.isLt,totalN]
  change (∑ i : Fin t.1, if incident m t k.val i.val then 1 else 0) = (G.star k).card
  simp only [d.branch,← sum_filter]
  simp

theorem tied (k : Fin (count t+1)) : tieCount x k.val = (G.nodes S).balanced k := by
  simp only [tieCount,census,Bool.and_eq_true,decide_eq_true_eq,
    d.loads_eq v,d.degrees_eq,Sites.balanced]

omit d in
theorem dense : common x = true ↔ Sites.dense (count t+1) S.card := by
  simp only [common,census,Describes.graph_size,tally_eq v,Bool.or_eq_true,
    decide_eq_true_eq,Sites.dense]

theorem special : ruleThree x = true ↔ (G.nodes S).special S.card := by
  have c : x.1.1 = count t+1 := rfl
  rw [ruleThree,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,decide_eq_true_eq,dense v,c,totalN]
  simp only [d.tied v,Sites.special]

theorem rates_eq (k : Fin (count t+1)) : rates x k.val = (G.nodes S).scores S.card k := by
  have c : x.1.1 = count t+1 := rfl
  rw [rates,c,tab_in _ _ k.isLt,score]
  simp only [dense v,d.special v,d.tied v]
  simp only [census,d.loads_eq v,d.degrees_eq,
    Sites.scores,Sites.excess,Sites.surplus,Bool.and_eq_true,decide_eq_true_eq,ite_apply]

theorem pick_eq (k : Fin (count t+1)) :
    (rules (graph m t) m t.1 w).2 k.val = true ↔ k ∈ G.pick S := by
  change chosen (graph m t) (rates x) k.val = true ↔ _
  rw [chosen,Describes.graph_size,tab_in _ _ k.isLt,Locations.pick,Sites.chosen,Sites.in_group]
  simp only [heavy,amount,totalN,Sites.heavy,Sites.weight,Bool.and_eq_true,
    Describes.graph_size,d.rates_eq v]
  simp only [graph,d.tint,decide_eq_true_eq]
  rfl

end ForSet

end

/-! All scores are computed by scalar tests or sums. -/
section
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {m p n e M : I → ℕ} {g : I → Graph} {t : I → TreeData}
  {w : I → Mem Bool} {a : I → Mem ℤ} {T : I → ℝ}

abbrev Agenda := Graph × ℕ × ℕ × Mem Bool

theorem paid_census (q : Square n T) (v : ∀ i, (g i).1 < n i)
    (mx : ∀ i, m i < n i) (ex : ∀ i, e i < n i) :
    Paid F (fun i => (g i,m i,e i,w i)) (fun i => census (g i) (m i) (e i) (w i)) T := by
  let b := fun i => (g i,m i,e i,w i)
  have h := q.budget
  have u := Fixed.var (F := F) (X := Agenda)
  have y := Fixed.var (F := F) (X := Agenda × ℕ)
  have x := Fixed.var (F := F) (X := (Agenda × ℕ) × ℕ)
  have z := x.fst.fst
  have loc := (z.fst.snd.fst.get x.snd).eq x.fst.snd
  have live := (z.snd.snd.snd.get x.snd).both loc
  have edge := (z.fst.snd.snd.fst.get x.fst.snd).get x.snd
  have r := u.snd.fst.sumN (y.fst.snd.snd.snd.get y.snd).ofBool b h
    (fun i => q.line i (mx i).le)
  have s := u.fst.fst.tableSum u.snd.fst live.ofBool b h (fun i => q.rect i (v i).le (mx i))
  have d := u.fst.fst.tableSum u.snd.snd.fst edge.ofBool b h
    (fun i => q.rect i (v i).le (ex i))
  exact ((u.fst.fst.paid b h).pair r).pair (s.pair d)

theorem fixed_common : Fixed F common := by
  have x := Fixed.var (F := F) (X := Census)
  exact (x.fst.fst.eq (.num 1)).either (((Fixed.num 4).times x.fst.fst).leN x.fst.snd)

theorem fixed_tieCount : Fixed F (fun x : Census × ℕ => tieCount x.1 x.2) := by
  have x := Fixed.var (F := F) (X := Census × ℕ)
  have d := x.fst.snd.snd.get x.snd
  exact ((d.leN (.num 2)).both (d.eq (x.fst.snd.fst.get x.snd))).ofBool

theorem paid_ruleThree {c : I → Census} (h : Budget T) (l : ∀ i, ((c i).1.1:ℝ) ≤ T i) :
    Paid F c (fun i => ruleThree (c i)) T := by
  have z := Fixed.var (F := F) (X := Census)
  have r := z.fst.fst.sumN fixed_tieCount c h l
  have x := Fixed.var (F := F) (X := Census × ℕ)
  exact ((Paid.input (a := c) (F := F) (T := T)).pair r).thenFixed
    ((x.fst.seq fixed_common).neg.both
      (x.fst.fst.fst.leN ((Fixed.num 4).times x.snd))) h

theorem paid_rules (q : Square n T) (v : ∀ i, (g i).1 < n i)
    (mx : ∀ i, m i < n i) (ex : ∀ i, e i < n i) :
    Paid F (fun i => (g i,m i,e i,w i)) (fun i => rules (g i) (m i) (e i) (w i)) T := by
  have l := fun i => q.line i (v i).le
  have h := q.budget
  have c := paid_census (F := F) (w := w) q v mx ex
  have s := c.seq (paid_ruleThree h l)
  have x := Fixed.var (F := F) (X := (Census × Bool) × ℕ)
  have r := x.fst.fst.snd.fst.get x.snd
  have d := x.fst.fst.snd.snd.get x.snd
  have z := (x.fst.fst.seq fixed_common).branch (r.dec d)
    (x.fst.snd.branch ((x.fst.fst.pair x.snd).seq fixed_tieCount)
      (((d.leN (.num 2)).both (d.lt r)).ofBool))
  have y := Fixed.var (F := F) (X := Census × Bool)
  have f := (c.pair s).seq (y.fst.fst.fst.payTab (.num 0) z _ h l)
  exact s.pair (((Paid.input (a := fun i => (g i,m i,e i,w i))).fst.pair f).seq
    (paid_chosen q v))

end

end NR53.Forest
