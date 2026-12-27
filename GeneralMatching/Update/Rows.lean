import GeneralMatching.Update.Variables

/-! (3) を四種類の行に変換する。各種類は明示的なリストで一度ずつ列挙する。 -/
namespace GM.Move
open Finset Twin
noncomputable section

def nonneg (i : ℕ) : Clause := (4*i,minus (auxId i),minus (auxId i),0)
def floorRow (F : Tree) (i : ℕ) : Clause := (4*i+1,plus (varId i),minus (above F i),0)
def capRow (F : Tree) (y : ℕ → Money) (i : ℕ) : Clause :=
  (4*i+2,plus (above F i),minus (varId i),ofLex (y i))
def edgeRow (g : Ends) (s : ℕ → Money) (e : ℕ) : Clause :=
  (4*e+3,plus (varId (g.a e)),plus (varId (g.b e)),ofLex (s e))

structure Rows (F : Tree) (G : Network) (c y : ℕ → Money) (l : Clauses) : Prop where
  parts : ∃ a b u v : Clauses, Catalog F.R nonneg a ∧ Catalog F.I (floorRow F) b ∧
    Catalog F.branch (capRow F y) u ∧
    Catalog (outsideSet F G) (edgeRow G.toEnds (slack F G.toEnds c y)) v ∧
    l = a ++ b ++ u ++ v

variable {F : Tree} {G : Network} {c y : ℕ → Money} {l : Clauses} {i j : ℕ} {a : Clause}
  {V : Type} [AddCommGroup V]

@[simp] theorem eval_nonneg (z : ℕ → V) (i : ℕ) :
    eval z (nonneg i) = -inc z i + -inc z i := rfl
@[simp] theorem eval_floor (F : Tree) (z : ℕ → V) (i : ℕ) :
    eval z (floorRow F i) = -dec F z i := by
  rw [dec,neg_sub,sub_eq_add_neg]; rfl
@[simp] theorem eval_cap (F : Tree) (y : ℕ → Money) (z : ℕ → V) (i : ℕ) :
    eval z (capRow F y i) = dec F z i := by
  rw [dec,sub_eq_add_neg]; rfl
@[simp] theorem eval_edge (g : Ends) (s : ℕ → Money) (z : ℕ → V) (e : ℕ) :
    eval z (edgeRow g s e) = z (varId (g.a e))+z (varId (g.b e)) := rfl

@[simp] theorem bound_nonneg (i : ℕ) : toLex (bound (nonneg i)) = 0 := rfl
@[simp] theorem bound_floor (F : Tree) (i : ℕ) : toLex (bound (floorRow F i)) = 0 := rfl
@[simp] theorem bound_cap (F : Tree) (y : ℕ → Money) (i : ℕ) :
    toLex (bound (capRow F y i)) = y i := rfl
@[simp] theorem bound_edge (g : Ends) (s : ℕ → Money) (e : ℕ) :
    toLex (bound (edgeRow g s e)) = s e := rfl

namespace Rows

theorem mem (h : Rows F G c y l) : a ∈ l ↔
    ((∃ i ∈ F.R, nonneg i = a) ∨ (∃ i ∈ F.I, floorRow F i = a) ∨
    (∃ i ∈ F.branch, capRow F y i = a) ∨
    (∃ e ∈ outsideSet F G, edgeRow G.toEnds (slack F G.toEnds c y) e = a)) := by
  obtain ⟨s,t,u,v,ha,hb,hc,hd,rfl⟩ := h.parts
  simp only [List.mem_append,ha.mem,hb.mem,hc.mem,hd.mem,or_assoc]

theorem root (h : Rows F G c y l) (hi : i ∈ F.R) : nonneg i ∈ l :=
  h.mem.mpr (.inl ⟨i,hi,rfl⟩)
theorem floor (h : Rows F G c y l) (hi : i ∈ F.I) : floorRow F i ∈ l :=
  h.mem.mpr (.inr (.inl ⟨i,hi,rfl⟩))
theorem cap (h : Rows F G c y l) (hi : i ∈ F.branch) : capRow F y i ∈ l :=
  h.mem.mpr (.inr (.inr (.inl ⟨i,hi,rfl⟩)))
theorem edge (h : Rows F G c y l) (hi : i ∈ outsideSet F G) :
    edgeRow G.toEnds (slack F G.toEnds c y) i ∈ l :=
  h.mem.mpr (.inr (.inr (.inr ⟨i,hi,rfl⟩)))

theorem labels (h : Rows F G c y l) : (l.map Prod.fst).Nodup := by
  obtain ⟨s,t,u,v,ha,hb,hc,hd,rfl⟩ := h.parts
  rw [List.map_append,List.map_append,List.map_append]
  have a := ha.map Prod.fst
  have b := hb.map Prod.fst
  have d := hc.map Prod.fst
  have e := hd.map Prod.fst
  have h₁ := a.nodup (by intro i _ j _ eq; change 4*i=4*j at eq; omega)
  have h₂ := b.nodup (by intro i _ j _ eq; change 4*i+1=4*j+1 at eq; omega)
  have h₃ := d.nodup (by intro i _ j _ eq; change 4*i+2=4*j+2 at eq; omega)
  have h₄ := e.nodup (by intro i _ j _ eq; change 4*i+3=4*j+3 at eq; omega)
  refine ((h₁.append h₂ ?_).append h₃ ?_).append h₄ ?_
  all_goals
    intro k hk hk'
    simp only [List.mem_append,a.mem,b.mem,d.mem,e.mem,nonneg,floorRow,capRow,edgeRow] at hk hk'
    grind

theorem sum (h : Rows F G c y l) (f : Clause → ℝ) :
    ∑ a ∈ l.toFinset, f a =
    (∑ i ∈ F.R, f (nonneg i)) + (∑ i ∈ F.I, f (floorRow F i)) +
    (∑ i ∈ F.branch, f (capRow F y i)) +
    ∑ e ∈ outsideSet F G, f (edgeRow G.toEnds (slack F G.toEnds c y) e) := by
  rw [List.sum_toFinset _ (h.labels.of_map _)]
  obtain ⟨s,t,u,v,ha,hb,hc,hd,rfl⟩ := h.parts
  simp only [List.map_append,List.sum_append,ha.sum,hb.sum,hc.sum,hd.sum]

theorem length (h : Rows F G c y l) : l.length = F.R.card + F.I.card + F.branch.card +
    (outsideSet F G).card := by
  obtain ⟨s,t,u,v,ha,hb,hc,hd,rfl⟩ := h.parts
  simp only [List.length_append,ha.length,hb.length,hc.length,hd.length]

end Rows
end
end GM.Move
