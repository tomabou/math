import GeneralMatching.Update.Prices

/-! (2) と (3) の変数変換。偶数番は節点、奇数番は仮の親を表す。 -/
namespace GM.Move
open Finset Twin
noncomputable section
variable {F : Tree} {i j : ℕ}

def varId (i : ℕ) := 2*i
def auxId (i : ℕ) := 2*i+1
def above (F : Tree) (i : ℕ) := if i ∈ F.R then auxId i else varId (F.parent i)

theorem above_root (hi : i ∈ F.R) : above F i = auxId i := if_pos hi
theorem above_kid (hi : i ∈ F.I) (hj : j ∈ F.C i) : above F j = varId i := by
  rw [above,if_neg (Tree.nonroot hi hj),Tree.parent_eq hi hj]

theorem above_ne (hi : i ∈ F.I) : above F i ≠ varId i := by
  by_cases h : i ∈ F.R
  · rw [above_root h,auxId,varId]; omega
  obtain ⟨ha,hb⟩ := Tree.up hi h
  rw [above_kid ha hb,varId,varId]
  have := Tree.child_ne ha hb
  omega

theorem above_small {q : ℕ} (lim : ∀ i ∈ F.I, 4*i+3 < q) (hi : i ∈ F.I) : above F i < q := by
  by_cases h : i ∈ F.R
  · rw [above_root h,auxId]; have := lim i hi; omega
  obtain ⟨ha,hb⟩ := Tree.up hi h
  rw [above_kid ha hb,varId]; have := lim _ ha; omega

variable {A : Type} [AddCommGroup A]

def inc (z : ℕ → A) (i : ℕ) := z (auxId i)
def dec (F : Tree) (z : ℕ → A) (i : ℕ) := z (above F i) - z (varId i)
def assign (F : Tree) (b r : ℕ → A) (i : ℕ) :=
  if i % 2 = 0 then delta F b r (i/2) else b (i/2)

theorem delta_eq (z : ℕ → A) (hi : i ∈ F.I) : delta F (inc z) (dec F z) i = z (varId i) := by
  refine F.up_induction (P:=fun i => delta F (inc z) (dec F z) i = z (varId i)) ?_ ?_ i hi
  · intro j hj
    rw [root_delta hj,dec,above_root hj,inc,sub_sub_cancel]
  · intro u hu ih j hj
    rw [child_delta hu hj,ih,dec,above_kid hu hj,sub_sub_cancel]

@[simp] theorem node_value (F : Tree) (b r : ℕ → A) (i : ℕ) :
    assign F b r (varId i) = delta F b r i := by
  unfold assign varId
  rw [if_pos (by omega),show 2*i / 2 = i by omega]

@[simp] theorem inc_value (F : Tree) (b r : ℕ → A) (i : ℕ) :
    inc (assign F b r) i = b i := by
  unfold inc assign auxId
  rw [if_neg (by omega),show (2*i+1)/2 = i by omega]

theorem dec_value (b r : ℕ → A) (hi : i ∈ F.I) : dec F (assign F b r) i = r i := by
  by_cases h : i ∈ F.R
  · rw [dec,above_root h,node_value,root_delta h]
    rw [show assign F b r (auxId i) = b i from inc_value F b r i,sub_sub_cancel]
  obtain ⟨ha,hb⟩ := Tree.up hi h
  rw [dec,above_kid ha hb,node_value,node_value,child_delta ha hb,sub_sub_cancel]

theorem assign_eq (F : Tree) (b r : ℕ → A) : inc (assign F b r) = b := funext (inc_value F b r)

theorem delta_congr {b b' r r' : ℕ → A}
    (hb : ∀ j ∈ F.R, b j = b' j) (hr : ∀ j ∈ F.I, r j = r' j) (hi : i ∈ F.I) :
    delta F b r i = delta F b' r' i := by
  rw [delta,delta,hb _ (Tree.index hi)]
  exact congrArg _ (sum_congr rfl fun _ hj => hr _ (Tree.mem_anc.mp hj).1)

theorem shift_assign {G : Network} {c y b r : ℕ → Money} (eq : F.leaves = G.V)
    (h : Shift F G c y b r) : Shift F G c y (inc (assign F b r)) (dec F (assign F b r)) := by
  rw [assign_eq]
  refine ⟨h.inc,fun i hi => by rw [dec_value b r hi]; exact h.dec _ hi,
    fun i hi => by rw [dec_value b r (F.branch_sub hi)]; exact h.cap _ hi,?_⟩
  intro e he
  obtain ⟨ha,hb⟩ := bounds_I eq (outside_sub F G he)
  rw [delta_congr (fun i _ => rfl) (fun i hi => dec_value b r hi) ha,
    delta_congr (fun i _ => rfl) (fun i hi => dec_value b r hi) hb]
  exact h.limit _ he

end
end GM.Move
