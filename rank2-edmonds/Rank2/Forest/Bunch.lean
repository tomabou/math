import Rank2.Forest.RangeScan
import Rank2.OnlineRetry.Cap

/-! Selecting a batch of remote changes and charging its additional
sites. Static labels of the changed links are already available. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Retry
open Internal Circuit Secant Duo Charge
open scoped Classical

variable {m s : ℕ} {H J K T : Type} [Fintype H] [Online.Address H] [Field K] {F : Atlas m H}
    {P Q : Palette m J T K} {c : J} {W : Support m} {i : H}
    {f : Report m H} {x y : Fin m → K}

structure Bunch (f : Report m H) where
  keep : Finset H
  inside : keep ⊆ varied f

def marks (f : Report m H) (i : H) : Bool := (f i).isSome

def limit (f : Report m H) (s : ℕ) (_h : s ≤ (varied f).card) : Bunch f :=
  ⟨SortedCap.chosen (marks f) s,SortedCap.chosen_sub _ _⟩

theorem limit_card (h : s ≤ (varied f).card) : (limit f s h).keep.card = s :=
  (SortedCap.chosen_size _ _).trans (min_eq_left h)

/-- The condition below a positive capacity flag supplies only the
dependent membership proof. The index set itself is the list returned
by the charged traversal. -/
def takeMany {A : Wire} (f : Report m H) (s : ℕ) : Select A (Option (Bunch f)) :=
  (SortedCap.run (marks f) s).bind fun y =>
    if y.2 then
      if h : y.1 ⊆ varied f then .label (some ⟨y.1,h⟩) else .fail
    else .label none

def Batched (f : Report m H) (s : ℕ) : Option (Bunch f) → Prop
  | none => (varied f).card < s
  | some B => B.keep.card = s

theorem takeMany_ok [DecidableEq K] {A : Wire} (g : Gauge K) (x : A K)
    (f : Report m H) (s : ℕ) :
    Selects g (takeMany f s) x (Batched f s) (8*Fintype.card H+4) 0 := by
  refine ((SortedCap.run_ok g x (marks f) s).bind (v:=0) (b:=0) ?_).weaken le_rfl le_rfl
  rintro _ rfl
  have hs : SortedCap.chosen (marks f) s ⊆ varied f := SortedCap.chosen_sub _ _
  dsimp only
  split
  · next h =>
    exact Selects.label (limit_card (f:=f) (of_decide_eq_true h))
  next h => exact Selects.label (lt_of_not_ge (mt decide_eq_true h))

namespace Bunch
variable (G : Bunch f)

def item (i : ↥G.keep) : Choice m :=
  (f i.val).get ((Finset.mem_filter.mp (G.inside i.property)).2)

theorem get (i : ↥G.keep) : f i.val = some (G.item i) :=
  (Option.some_get _).symm

def node (W : Support m) : Node m ↥G.keep :=
  ⟨W,fun i => (G.item i).1⟩

theorem mass (W : Support m) : (G.node W).mass = count W + 2*G.keep.card := by
  simp only [node,Node.mass,Fintype.card_coe]

theorem listed (hf : ∀ i, Lists F W c P Q i (f i)) (i : ↥G.keep) :
    Remote F W i.val ∧ (G.node W).edge i ∈ links (F.tree i.val) ∧
      Secant.Distinct c ((G.node W).edge i) P Q := by
  have h := hf i.val
  rw [G.get] at h
  exact h

theorem active (hF : Covers F) (hW : Inside W F.active)
    (hf : ∀ i, Lists F W c P Q i (f i)) :
    Inside (G.node W).area F.active :=
  Node.inside hW fun i => (Link.inside (G.listed hf i).2.1).trans (hF.inside i.val)

theorem diff (hF : Covers F) (hW : Inside W F.active)
    (hf : ∀ i, Lists F W c P Q i (f i)) (hp : Standing F c P)
    (hq : Standing F c Q) (ha : Aligned P x Q y) (hw : Within W x y) :
    Diff (G.node W) c P x Q y := by
  have hx := G.active hF hW hf
  refine ⟨?_,⟨fun _ hj => hp.live _ (hx _ hj),?_⟩,⟨fun _ hj => hq.live _ (hx _ hj),?_⟩,
    ha,hw,fun i => (G.listed hf i).2.2⟩
  · intro i j hj
    have ht := G.listed hf i
    exact ht.1.2 _ (Link.inside ht.2.1 _ hj)
  · exact fun i => (hp.safe hF (G.listed hf i).2.1).orient
  · exact fun i => (hq.safe hF (G.listed hf i).2.1).orient

def entries (u : ↥G.keep → Signal m) :=
  (Online.ordered Finset.univ).map fun i => (i.val,u i)

theorem entries_length (u : ↥G.keep → Signal m) :
    (G.entries u).length = G.keep.card := by simp [entries]

theorem entries_map (c : J) (u : ↥G.keep → Signal m) :
    (G.entries u).map (fun z => Signal.rule (T := T) c z.2) = ruleList c u := by
  rw [entries,List.map_map,List.map_eq_flatMap]
  rfl

end Bunch

structure Deck (m : ℕ) (H : Type) where
  scope : Support m
  extra : List (H × Signal m)

namespace Deck
variable {D : Deck m H}

def mass (D : Deck m H) := count D.scope + D.extra.length

def rules (D : Deck m H) (c : J) (l : List (Test (Key m J T))) :=
  l ++ D.extra.map (fun z => Signal.rule c z.2)

def records (D : Deck m H) := (D.extra.map Prod.fst).toFinset

def add (D : Deck m H) (G : Bunch f) (u : ↥G.keep → Signal m) : Deck m H :=
  ⟨(G.node D.scope).area,D.extra ++ G.entries u⟩

theorem add_rules (D : Deck m H) (G : Bunch f) (u : ↥G.keep → Signal m)
    (c : J) (l : List (Test (Key m J T))) :
    (D.add G u).rules c l = D.rules c l ++ ruleList c u := by
  simp only [rules,add,List.map_append,G.entries_map,List.append_assoc]

theorem add_mass (D : Deck m H) (G : Bunch f) (u : ↥G.keep → Signal m) :
    (D.add G u).mass ≤ D.mass + 3*G.keep.card := by
  have he := (G.node D.scope).width
  rw [G.mass] at he
  simp only [mass,add,List.length_append,G.entries_length]
  omega

theorem add_count (D : Deck m H) (G : Bunch f) (u : ↥G.keep → Signal m) :
    G.keep.card ≤ (D.add G u).records.card := by
  refine Finset.card_le_card fun i hi => ?_
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i,u ⟨i,hi⟩),List.mem_append_right _
    (List.mem_map.mpr ⟨⟨i,hi⟩,by simp,rfl⟩),rfl⟩)

omit [Fintype H] [Online.Address H] in
theorem rules_weight (D : Deck m H) (c : J) (l : List (Test (Key m J T))) :
    weight (D.rules c l) ≤ weight l + 653*D.extra.length := by
  rw [rules,weight_append]
  refine Nat.add_le_add_left ?_ _
  generalize D.extra = v
  induction v with
  | nil => simp
  | cons z v ih =>
    rw [List.map_cons,weight_cons,List.length_cons,Signal.rule,Test.weight_single]
    have := outward_weight (T := T) (c := c) (d := c) (i := z.2.i) (j := z.2.j) z.2.mode
    omega

end Deck
end Rank2.Forest.Retry
