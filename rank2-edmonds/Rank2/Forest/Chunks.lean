import Rank2.Forest.PanelCode

/-! A deterministic decomposition of the long index set, followed by
sequential elimination of bounded-width panels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Thin
open Elim

variable {J : Type} [DecidableEq J] {n d : ℕ}

def total : List (Finset J) → Finset J
  | [] => ∅
  | T::l => T ∪ total l

def portions (n : ℕ) : ℕ → List J → List (Finset J)
  | 0, _ => []
  | d+1, l => (l.take n).toFinset :: portions n d (l.drop n)

theorem apportioned (l : List J) (hl : l.length ≤ n*d) :
    total (portions n d l) = l.toFinset ∧
    (portions n d l).length = d ∧
    (∀ T ∈ portions n d l, T.card ≤ n) ∧
    ((portions n d l).map Finset.card).sum ≤ l.length := by
  induction d generalizing l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    simp [he,portions,total]
  | succ d ih =>
    obtain ⟨hu,hm,hn,hs⟩ := ih (l.drop n) (by
      rw [List.length_drop]
      rw [Nat.mul_succ] at hl
      omega)
    have ht := List.toFinset_card_le (l:=l.take n)
    rw [List.length_take] at ht
    refine ⟨?_,?_,?_,?_⟩
    · rw [portions,total,hu,←List.toFinset_append,List.take_append_drop]
    · rw [portions,List.length_cons,hm]
    · intro T hT
      rcases List.mem_cons.mp hT with hT|hT
      · exact hT.symm ▸ ht.trans (min_le_left ..)
      exact hn T hT
    · rw [List.length_drop] at hs
      rw [portions,List.map_cons,List.sum_cons]
      omega

theorem disjoint (l : List J) (hl : l.Nodup) (n d : ℕ) :
    (portions n d l).Pairwise Disjoint := by
  have sub (d : ℕ) (l : List J) :
      ∀ S ∈ portions n d l, S ⊆ l.toFinset := by
    induction d generalizing l with
    | zero => simp [portions]
    | succ d ih =>
      intro S hS i hi
      rcases List.mem_cons.mp hS with rfl|ht
      · exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hi))
      exact List.mem_toFinset.mpr
        (List.mem_of_mem_drop (List.mem_toFinset.mp (ih _ _ ht hi)))
  induction d generalizing l with
  | zero => simp [portions]
  | succ d ih =>
    rw [portions,List.pairwise_cons]
    refine ⟨?_,ih _ hl.drop⟩
    intro S hS
    apply Finset.disjoint_left.mpr
    intro i hi hm
    have he := List.nodup_append.mp
      (show (l.take n ++ l.drop n).Nodup by rwa [List.take_append_drop])
    exact he.2.2 i (List.mem_toFinset.mp hi) i (List.mem_toFinset.mp (sub d _ _ hS hm)) rfl

theorem split_exists (S : Finset J) (_hn : 0 < n) (hs : S.card ≤ n*d) :
    ∃ l, total l = S ∧ l.length ≤ d ∧ ∀ T ∈ l, T.card ≤ n := by
  obtain ⟨hu,hm,he,_⟩ := apportioned (n:=n) (d:=d) S.toList (by simpa)
  exact ⟨_,hu.trans (Finset.toList_toFinset S),hm.le,he⟩
theorem split_bound (n u : ℕ) (hn : 0 < n) : u ≤ n*(u/n+1) := by
  rw [Nat.mul_succ]
  have he := Nat.mod_add_div u n
  have hl := Nat.mod_lt u hn
  omega

def chunks (J : Type) [DecidableEq J] [Fintype J] (n : ℕ) : List (Finset J) :=
  portions n (Fintype.card J/n+1) Finset.univ.toList

theorem chunks_spec [Fintype J] (hn : 0 < n) :
    total (chunks J n) = Finset.univ ∧ (chunks J n).length ≤ Fintype.card J/n+1 ∧
      ∀ T ∈ chunks J n, T.card ≤ n := by
  obtain ⟨hu,hm,he,_⟩ := apportioned (n:=n) (d:=Fintype.card J/n+1) (Finset.univ : Finset J).toList
    (by simpa using split_bound n (Fintype.card J) hn)
  exact ⟨hu.trans (Finset.toList_toFinset _),hm.le,he⟩

theorem chunks_disjoint [Fintype J] : (chunks J n).Pairwise Disjoint :=
  disjoint _ (Finset.nodup_toList _) _ _
variable {I K : Type} [Field K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {A B : Wire} {x : A K} {g : Gauge K} {w h v b H : ℕ}
    {M : Matrix I J K} {m : Bank A I J}
    {R : B K → Prop} {k : Finset J → Code A B} {q : Pool I J}

def scan (m : Bank A I J) (q : Pool I J) (k : Finset J → Code A B) :
    List (Finset J) → Finset J → Code A B
  | [], S => k S
  | T::l, S => reduce m q (S ∪ T) (scan m q k l)
theorem scan_runs [Fintype J] (hm : Delivers g m x M 4 h)
    (hq : Solves q n w H) (hn : 0 < n) (hi : Fintype.card I ≤ n)
    {l : List (Finset J)} (hl : ∀ T ∈ l, T.card ≤ n) {S D : Finset J}
    (hs : S.card ≤ n) (hc : Covers M S D)
    (hk : ∀ T, T.card ≤ n → Covers M T (D ∪ total l) → Runs g (k T) x R v b) :
    Runs g (scan m q k l S) x R (l.length*reduceW n w + v) (max (panelH n h H) b) := by
  induction l generalizing S D with
  | nil =>
    exact (hk S hs (by simpa [total] using hc)).weaken (Nat.le_add_left ..) (le_max_right ..)
  | cons T l ih =>
    have ht : T.card ≤ n := hl T (by simp)
    have he : (S ∪ T).card ≤ 2*n := (Finset.card_union_le ..).trans (by omega)
    rw [scan,List.length_cons,Nat.succ_mul]
    refine (reduce_runs hm hq hn hi he (v := l.length*reduceW n w+v)
      (b := max (panelH n h H) b) ?_).weaken (by omega) (by omega)
    intro E hh hc'
    refine ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)) hh (hc.next hc') ?_
    intro F hf hF
    rw [Finset.union_assoc] at hF
    exact hk F hf hF

end Rank2.Forest.Thin

