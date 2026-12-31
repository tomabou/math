import Rank2.Large.Order
import Rank2.Large.Chunks

/-! Copying a row panel uses a fixed list of source addresses and one
indexed write per row. In particular there is no search for an inverse
to the injection in the generated panel code. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Chunks
open Matrix Finset Run Code

variable {n N : ℕ} {I U T K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype U] [Online.Address U] [Fintype T] [Online.Address T] [DecidableEq U]

def rows (f : I ↪ Fin n × U) (c : Fin n) :=
  (univ : Finset I).filter fun i => (f i).1 = c

omit [Fintype U] [DecidableEq U] [Online.Address I] [Online.Address U] in
theorem on_panel (f : I ↪ Fin n × U) (c : Fin n) {i : I} :
    i ∈ rows f c ↔ (f i).1 = c := by simp [rows]

omit [DecidableEq U] [Online.Address I] [Online.Address U] in
theorem panel_bound (f : I ↪ Fin n × U) (c : Fin n) :
    (rows f c).card ≤ Fintype.card U := by
  rw [← card_univ]
  apply card_le_card_of_injOn (fun i => (f i).2) (fun _ _ => mem_univ _)
  intro i hi j hj he
  exact f.injective (Prod.ext (((on_panel f c).mp hi).trans ((on_panel f c).mp hj).symm) he)

def supply (f : I ↪ Fin n × U) : List I → Code (Mat I T) (Mat U T)
  | [] => matrix fun _ _ => .lit false
  | i::l => .write (supply f l) (.addr (f i).2) (.atIdx .arg i)

def assembled (f : I ↪ Fin n × U) (L : Matrix I T K) : List I → U → T → K
  | [] => fun _ _ => 0
  | i::l => Function.update (assembled f L l) (f i).2 (L i)

omit [Online.Address I] [Online.Address U] [Online.Address T] in
theorem supply_ok (f : I ↪ Fin n × U) (g : Gauge K) (L : Matrix I T K) (l : List I) :
    Meets ((supply f l).run (height g) L) (assembled f L l)
      (matCost (Fintype.card U) (Fintype.card T) 1 + l.length*4) 2 := by
  induction l with
  | nil =>
    rw [supply,assembled,List.length_nil,zero_mul,add_zero]
    exact Code.tab_meets (w := Fintype.card T * (1+2))
      fun _ => Code.tab_meets (w := 1) fun _ => ⟨rfl,le_rfl,height_zero g⟩
  | cons i l ih =>
    rw [supply,assembled,List.length_cons,Nat.succ_mul,← Nat.add_assoc]
    exact ⟨by simp only [Code.run,Run.bind_val,Run.step,Code.atIdx,Run.pure,ih.1],
      Nat.add_le_add_right ih.2.1 _,max_le ih.2.2 (Nat.zero_le _)⟩

omit [Fintype I] [Fintype U] [DecidableEq K] [Fintype T] [Online.Address I] [Online.Address U] [Online.Address T] in
theorem fill_on (f : I ↪ Fin n × U) (c : Fin n) (L : Matrix I T K)
    (l : List I) (h : ∀ j ∈ l, (f j).1 = c) {i : I} (hi : i ∈ l) :
    assembled f L l (f i).2 = L i := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    by_cases he : i = j
    · subst j; simp [assembled]
    · have hn : (f i).2 ≠ (f j).2 := by
        intro hf
        exact he (f.injective (Prod.ext ((h i hi).trans (h j List.mem_cons_self).symm) hf))
      rw [assembled,Function.update_of_ne hn]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) ((List.mem_cons.mp hi).resolve_left he)

omit [Fintype I] [Fintype U] [DecidableEq K] [Fintype T] [Online.Address I] [Online.Address U] [Online.Address T] in
theorem fill_off (f : I ↪ Fin n × U) (L : Matrix I T K)
    (l : List I) (i : U) (h : ∀ j ∈ l, i ≠ (f j).2) :
    assembled f L l i = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [assembled,Function.update_of_ne (h j List.mem_cons_self)]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

def partCode (f : I ↪ Fin n × U) (c : Fin n) : Code (Mat I T) (Mat U T) :=
  supply f (Online.ordered (rows f c))

def partWork (u t : ℕ) := matCost u t 1 + u*4

omit [Online.Address T] [Online.Address U] in
theorem partCode_ok (f : I ↪ Fin n × U) (c : Fin n) (g : Gauge K) (L : Matrix I T K) :
    Reads g (partCode f c) L (part f c L)
      (partWork (Fintype.card U) (Fintype.card T)) 2 := by
  have hm := supply_ok f g L (Online.ordered (rows f c))
  have hx : assembled f L (Online.ordered (rows f c)) = fun i j => part f c L i j := by
    funext i j
    by_cases hs : ∃ t, f t = (c,i)
    · obtain ⟨t,ht⟩ := hs
      have ha : (f t).1 = c := congrArg Prod.fst ht
      have hb : (f t).2 = i := congrArg Prod.snd ht
      rw [← hb,fill_on f c L _ (fun _ h => (on_panel f c).mp (Online.mem_ordered.mp h))
        (Online.mem_ordered.mpr ((on_panel f c).mpr ha)),← ha,part_at]
    · have ht (t : I) (h : t ∈ (Online.ordered (rows f c))) : i ≠ (f t).2 :=
        fun hi => hs ⟨t,Prod.ext ((on_panel f c).mp (Online.mem_ordered.mp h)) hi.symm⟩
      rw [fill_off f L _ i ht,part,Matrix.of_apply,dite_eq_right hs]
  rw [hx,Online.length_ordered] at hm
  exact hm.weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _ (panel_bound f c)) _) le_rfl

theorem partWork_le {u t : ℕ} (hp : 0 < N) (hu : u ≤ N) (ht : t ≤ N) :
    partWork u t ≤ 13*(N*N) := by
  have hi := Nat.mul_le_mul hu ht
  have hj := Nat.le_mul_of_pos_right N hp
  unfold partWork matCost
  simp only [Nat.mul_add,← Nat.mul_assoc]
  rw [Nat.mul_assoc 13]
  omega

end Rank2.Large.Chunks
