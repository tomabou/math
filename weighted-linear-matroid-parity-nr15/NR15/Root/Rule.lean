import NR15.Root.HighMotion
import NR53.RulesCost

/-! Linear scans after the NR53 forest census. The mass table has one
entry per position, independent of the active mask. -/
set_option autoImplicit false
namespace NR15.Root.Rule
open NR53 NR53.Forest NR53.Forest.Graph Finset Locations Phase
variable {m h : ℕ} {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {w : Mem Bool} {a : Mem ℕ}
  {mass : Fin (count t+1) → ℕ}

def excess (x : Census) (j : ℕ) := x.2.1 j - x.2.2 j
def unit (x : Census) := decide (x.1.2 ≤ 8*totalN x.1.1 (excess x))
def score (x : Census) (a : Mem ℕ) (h : ℕ) (q : Bool) (j : ℕ) :=
  if q then excess x j else if decide (a j ≤ h) then tieCount x j else 0
def rates (x : Census) (a : Mem ℕ) (h : ℕ) :=
  tab 0 x.1.1 (score x a h (unit x))
def select (g : Graph) (m e : ℕ) (w : Mem Bool) (a : Mem ℕ) (h : ℕ) :=
  let c := census g m e w
  (unit c, chosen g (rates c a h))
def run (m : ℕ) (t : TreeData) (w : Mem Bool) (a : Mem ℕ) (h : ℕ) :=
  select (graph m t) m t.1 w a h

section
variable (d : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
local notation "x" => census (graph m t) m (Prod.fst t) w
include d v
theorem excess_eq (k : Fin (count t+1)) : excess x k.val = (G.nodes S).excess k := by
  simp only [excess,census,d.loads_eq v,d.degrees_eq,NR53.Sites.excess]

theorem unit_eq : unit x = true ↔ Sites.common (G.nodes S) S.card := by
  have u : x.1.1 = count t+1 := rfl
  have s : x.1.2 = S.card := tally_eq v
  rw [unit,u,s,totalN,decide_eq_true_eq]
  simp only [excess_eq d v,Sites.common]

theorem rates_eq (aok : ∀ k : Fin (count t + 1), a k.val = mass k) (k : Fin (count t+1)) :
    rates x a h k.val = (if Sites.common (G.nodes S) S.card then
      (G.nodes S).excess else Sites.light (G.nodes S) mass h) k := by
  have u : x.1.1 = count t+1 := rfl
  rw [rates,u,tab_in _ _ k.isLt,score]
  simp only [unit_eq d v,excess_eq d v,aok,d.tied v,Sites.light,ite_apply,decide_eq_true_eq]

theorem correct (aok : ∀ k : Fin (count t + 1), a k.val = mass k) (h : ℕ) :
    let out := run m t w a h
    (out.1 = true ↔ Sites.common (G.nodes S) S.card) ∧
      ∀ k : Fin (count t+1), out.2 k.val = true ↔ k ∈ Sites.picked G S mass h := by
  refine ⟨unit_eq d v,?_⟩
  intro k
  change chosen (graph m t) (rates x a h) k.val = true ↔ _
  rw [chosen,Describes.graph_size,tab_in _ _ k.isLt,Sites.picked,Sites.choose,NR53.Sites.in_group]
  simp only [heavy,amount,totalN,NR53.Sites.heavy,NR53.Sites.weight,Bool.and_eq_true,
    Describes.graph_size,rates_eq d v aok]
  simp only [graph,d.tint,decide_eq_true_eq]
  rfl
end

section
variable {I : Type*} {F X : Type} [Field F] [DecidableEq F]
  {m h n e : I → ℕ} {g : I → Graph} {t : I → TreeData}
  {w : I → Mem Bool} {a : I → Mem ℕ} {T : I → ℝ} {input : I → X}

theorem fixed_excess : Fixed F (fun x : Census × ℕ => excess x.1 x.2) := by
  have x := Fixed.var (F := F) (X := Census × ℕ)
  exact (x.fst.snd.fst.get x.snd).dec (x.fst.snd.snd.get x.snd)

theorem paid_unit {c : I → Census} (b : Budget T) (l : ∀ i, ((c i).1.1:ℝ) ≤ T i) :
    Paid F c (fun i => unit (c i)) T := by
  have z := Fixed.var (F := F) (X := Census)
  have r := z.fst.fst.sumN fixed_excess c b l
  have x := Fixed.var (F := F) (X := Census × ℕ)
  exact ((Paid.input (a := c) (F := F) (T := T)).pair r).thenFixed
    (x.fst.fst.snd.leN ((Fixed.num 8).times x.snd)) b

theorem paid_select (q : Square n T) (v : ∀ i, (g i).1 < n i)
    (mx : ∀ i, m i < n i) (ex : ∀ i, e i < n i)
    (pg : Paid F input g T) (pm : Paid F input m T) (pe : Paid F input e T)
    (pw : Paid F input w T) (pa : Paid F input a T) (ph : Paid F input h T) :
    Paid F input (fun i => select (g i) (m i) (e i) (w i) (a i) (h i)) T := by
  have l := fun i => q.line i (v i).le
  have b := q.budget
  have c := (pg.pair (pm.pair (pe.pair pw))).seq (paid_census q v mx ex)
  have s := c.seq (paid_unit b l)
  let Z := Census × Bool × Mem ℕ × ℕ
  have y := Fixed.var (F := F) (X := Z)
  have x := Fixed.var (F := F) (X := Z × ℕ)
  have j := x.fst.fst.pair x.snd
  have g := x.fst.snd.snd
  have z := x.fst.snd.fst.branch (j.seq fixed_excess)
    (((g.fst.get x.snd).leN g.snd).branch (j.seq fixed_tieCount) (.num 0))
  have f := (c.pair (s.pair (pa.pair ph))).seq
    (y.fst.fst.fst.payTab (.num 0) z _ b l)
  exact s.pair ((pg.pair f).seq (paid_chosen q v))

theorem paid (q : Square n T) (mx : ∀ i, m i < n i) (ex : ∀ i, (t i).1+1 < n i)
    (pm : Paid F input m T) (pt : Paid F input t T) (pw : Paid F input w T)
    (pa : Paid F input a T) (ph : Paid F input h T) :
    Paid F input (fun i => run (m i) (t i) (w i) (a i) (h i)) T := by
  have g := (pm.pair pt).seq (paid_graph q mx ex)
  exact paid_select q (fun i => by
    rw [Describes.graph_size]
    exact (Nat.succ_le_succ (count_le (t i))).trans_lt (ex i)) mx
    (fun i => by have := ex i; omega) g pm pt.fst pw pa ph
end
end NR15.Root.Rule
