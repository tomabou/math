import NR53.HomeRows
import NR53.Bloom
import NR53.FirstShelf
import NR53.ViewCost

/-! Compatibility of the initial sparse table with the completed
basis dictionary. Only the r by 2p input rectangle is materialized. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {a : Roster} {i : ℕ}

section
variable {b : Mem Bool} {C : Grid F}

omit [DecidableEq F] in
theorem flat_entry (o : Order J S a) (mem : ∀ i : Fin p, b i.val = true ↔ i ∈ J)
    (u : LocalAxes J S) (j : Fin p × Bool) :
    flatRows r p b C (o.basisOrder u).val (2*j.1.val+leg j.2) =
      if j.1 ∈ J then 0 else table J S a C u j := by
  have l : 2*j.1.val+leg j.2 < 2*p := by cases j.2 <;> simp [leg]; omega
  have h : (2*j.1.val+leg j.2)/2 = j.1.val := by cases j.2 <;> simp [leg]; omega
  rw [flatRows,rectangle,tab_in _ _ (o.basisOrder u).isLt,tab_in _ _ l,h,
    table,Matrix.of_apply,row_eq o]
  simp [mem]

omit [DecidableEq F] in
theorem flat_blank (o : Order J S a) (u : LocalAxes J S) (l : 2*p ≤ i) :
    flatRows r p b C (o.basisOrder u).val i = 0 := by
  rw [flatRows,rectangle,tab_in _ _ (o.basisOrder u).isLt,tab_out _ _ l]

omit [DecidableEq F] in
theorem grid_initial (o : Order J S a) (mem : ∀ i : Fin p, b i.val = true ↔ i ∈ J)
    (N : ℕ) : gridOK ident (fill (table J S a C) (N+1)) (fullGrid r p b a C) := by
  intro x y
  rcases x with ⟨i,d⟩|i|⟨u,d⟩
  · by_cases e : i ∈ J
    · let z : LocalAxes J S := .inl (⟨i,e⟩,d)
      rw [show ident (Sum.inl (i,d) : Vertex p r (N+1)) = axisId (ids J S z) from rfl,home o]
      rcases y with j|j|⟨j,t⟩
      · simp only [fill,ident,dite_eq_left e]
        exact flat_entry o mem z _
      · exact flat_blank o z (by simp only [ident];omega)
      · exact flat_blank o z (by simp only [ident];omega)
    · have q : fullGrid r p b a C (ident (Sum.inl (i,d) : Vertex p r (N+1))) = fun _ => 0 :=
        away o _ _ (.inl (i,d)) e
      rw [q]
      rcases y with j|j|j <;> simp [fill,e]
  · by_cases e : i ∈ S
    · let z : LocalAxes J S := .inr ⟨i,e⟩
      rw [show ident (Sum.inr (.inl i) : Vertex p r (N+1)) = axisId (ids J S z) from rfl,home o]
      rcases y with j|j|⟨j,t⟩
      · simp only [fill,ident,dite_eq_left e]
        exact flat_entry o mem z _
      · exact flat_blank o z (by simp only [ident];omega)
      · exact flat_blank o z (by simp only [ident];omega)
    · have q : fullGrid r p b a C (ident (Sum.inr (.inl i) : Vertex p r (N+1))) = fun _ => 0 :=
        away o _ _ (.inr i) e
      rw [q]
      rcases y with j|j|j <;> simp [fill,e]
  · rw [beyond o b C _ (by simp only [ident];omega)]
    rcases y with j|j|j <;> rfl

end

/-! Establish the representation invariant before the first cell. -/
section

def baseLane (r p : ℕ) (a : Roster) : Ids :=
  (r,tab 0 r (basisId p a))

theorem lane_member (o : Order J S a) (z : LocalAxes J S) :
    visits (baseLane r p a) (axisId (ids J S z)) :=
  ⟨_,(o.basisOrder z).isLt,(tab_in _ _ (o.basisOrder z).isLt).trans (at_key o z)⟩

omit [Field F] [DecidableEq F] in
theorem base_lane (o : Order J S a) (A : Vertex p r (N+1) → Vertex p r (N+1) → F) :
    ShortLane r ident (cfg J S N) ((cfg J S N).start A) (baseLane r p a) := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  intro x m h
  change x ∈ ((cfg J S N).roots ++ (cfg J S N).input).toFinset at m
  rcases List.mem_append.mp (List.mem_toFinset.mp m) with left|right
  · obtain ⟨i,t,rfl⟩ := root_unit left
    exact lane_member o (.inr ⟨i,t⟩)
  · obtain ⟨i,b,rfl⟩ := input_real right
    have t : i ∈ J := of_decide_eq_true h
    exact lane_member o (.inl (⟨i,t⟩,b))

def emptyForest : ForestData := (Union.empty,fun _ => 0)

omit [Field F] [DecidableEq F] in
theorem root_sets (A : Vertex p r (N+1) → Vertex p r (N+1) → F) :
    Matches ident ((cfg J S N).start A) emptyForest :=
  ⟨Union.singletons ident_inj,fun _ _ => rfl⟩

def firstFrame (r p N : ℕ) (v : Answer) (a : Roster) (C : Grid F) : Frame F :=
  (((p,r,N),depth p r N,v.1,inputTape p v.1),fun _ => true,
    ((0,fun _ => inactive),fullGrid r p v.1 a C,baseLane r p a),emptyForest,rootShelf (rootTape r p v.2))

omit [DecidableEq F] in
theorem displayed (o : Order J S a) (v : Answer) (C : Grid F)
    (b : ∀ i : Fin p, v.1 i.val = true ↔ i ∈ J)
    (l : ∀ i : Fin r, v.2 i.val = true ↔ i ∈ S) :
    Displays J S N ((cfg J S N).start (fill (table J S a C) (N+1)))
      (firstFrame r p N v a C) := by
  refine ⟨⟨rfl,rfl,b,input_order b⟩,?_,rfl,grid_initial o b _,base_lane o _,root_sets _,?_,?_,?_⟩
  · intro i m
    obtain ⟨j,t,rfl⟩ := input_real m
    simp [firstFrame,UMP.HI.Config.start,cfg,UMP.HI.Reverse.setup]
  · unfold firstFrame shelves
    rw [root_order (J := J) (N := N) (p := p) l]
    exact root_housed _
  · constructor <;> simp [UMP.HI.Config.start]
  · intro x m g
    apply (base_lane (N := N) o (fill (table J S a C) (N+1))).hits _ _ g
    change x ∈ ((cfg J S N).roots ++ (cfg J S N).input).toFinset
    rcases m with l|r|⟨q,e,_⟩
    · exact List.mem_toFinset.mpr (List.mem_append.mpr (.inl l))
    · exact List.mem_toFinset.mpr (List.mem_append.mpr (.inr r))
    · exact (notMem_empty _ e).elim

def loadDesk (x : Ordinary.State F) :=
  wrap (firstFrame x.1.rows x.1.pairs (2*x.1.pairs+x.1.rows) x.2
    (roster x) (coords x.1 (roster x)))

theorem loaded {x : Ordinary.State F} (q : Valid x) :
    (task F (x.1.decode x.2.1) (singles x) (2*x.1.pairs+x.1.rows)).current (opened x) (loadDesk x) := by
  obtain ⟨o⟩ := q.order
  exact wrap_current (displayed o x.2 (coords x.1 (roster x))
    (fun i => by simp [Input.decode]) (fun i => by simp [singles]))

end

end NR53.Ordinary.HI
