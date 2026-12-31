import Rank2.OnlineLocal.SparseSeek
import Rank2.Jet.Mark
import Rank2.Online.Listing

/-! Sites for a jet are enumerated by two consecutive endpoints
for each member of the sparse set. The ambient space is never
scanned. The empty guard reads a cached count. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Series
open Online Online.Address Local Local.Sweep
variable {m : ℕ}

def endpoint (S : Bag (Fin m)) (i : ↥S.view) (j : Fin 2) : Dom S.view :=
  ⟨(i.val,j),by simp [Lens.sites,i.property]⟩

def pair (S : Bag (Fin m)) (i : ↥S.view) : List (Dom S.view) :=
  [endpoint S i 0,endpoint S i 1]

theorem member (S : Bag (Fin m)) :
    ∀ i ∈ S.list.val, i ∈ S.view := by rw [S.list_val];simp

def indices (S : Bag (Fin m)) : List (Dom S.view) :=
  (S.list.val.attachWith (fun i => i ∈ S.view) (member S)).flatMap (pair S)

theorem index_length (S : Bag (Fin m)) : (indices S).length = 2*S.count := by
  have ht : ∀ l, (List.flatMap (pair S) l).length = 2*l.length := by
    intro l;induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
      change 2+_=_
      omega
  unfold indices
  rw [ht,List.length_attachWith,S.list_val,length_ordered,S.card]

theorem index_all (S : Bag (Fin m)) (j : Dom S.view) : j ∈ indices S := by
  have hi : j.val.1 ∈ S.view := (Finset.mem_product.mp j.property).1
  refine List.mem_flatMap.mpr ⟨⟨j.val.1,hi⟩,?_,?_⟩
  · rw [List.mem_attachWith,S.list_val,mem_ordered];exact hi
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false]
  rcases show j.val.2=0 ∨ j.val.2=1 from by omega with h|h
  · exact Or.inl (Subtype.ext (Prod.ext rfl h))
  exact Or.inr (Subtype.ext (Prod.ext rfl h))

theorem index_sorted (S : Bag (Fin m)) : Sorted (indices S) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    simp [pair]
    change 2*i.val.val+0 < 2*i.val.val+1
    omega
  have hs := pairwise_ordered S.view
  have he : (S.list.val.attachWith (fun i => i ∈ S.view) (member S)).map Subtype.val =
      ordered S.view := by
    simpa only [List.map_id,id_eq,S.list_val] using
      List.attachWith_map_val (f:=id) (member S)
  rw [←he,List.pairwise_map] at hs
  refine hs.imp ?_
  intro i j hij x hx y hy
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact Address.mul_mono hij (0:Fin 2) 0
  · exact Address.mul_mono hij (0:Fin 2) 1
  · exact Address.mul_mono hij (1:Fin 2) 0
  · exact Address.mul_mono hij (1:Fin 2) 1

def indexList (S : Bag (Fin m)) : Run (List (Dom S.view)) :=
  let r := S.list
  ⟨(r.val.attachWith (fun i => i ∈ S.view) (member S)).flatMap (pair S),
    r.work+64*S.count+16,r.peak⟩

@[instance_reducible] def listing (S : Bag (Fin m)) : Listing (Dom S.view) where
  fee := price m+80
  empty := decide (S.count=0)
  make _ := indexList S
  test := by
    change decide (S.count=0)=true ↔ indices S=[]
    simp [←List.length_eq_zero_iff,index_length]
  sorted := index_sorted S
  all := index_all S
  work := by
    have hw : S.list.work ≤ price m*S.count +16 := S.list_cost.work
    change S.list.work+64*S.count+16 ≤ listCost (price m+80) (indices S).length
    simp only [index_length,listCost]
    have hh : S.count+1 ≤ 512*limit (2*S.count)*(2*S.count+1) :=
      (show S.count+1 ≤ 2*S.count+1 by omega).trans
        (Nat.le_mul_of_pos_left _ (by unfold limit;omega))
    exact le_trans (b:=(price m+80)*(S.count+1)) (by rw [Nat.mul_succ,Nat.add_mul];omega)
      (Nat.mul_le_mul_left _ hh)
  peak := S.list_cost.peak

end Rank2.OnlineLocal.Series
