import GeneralMatching.Transport.Pair
import GeneralMatching.Directed.Cycle

/-!
一般の有向弧を、始点と終点に分配する一行に変換する。
頂点を右側、弧番号を左側に置くため平行弧を区別できる。
全行の和は共通の U であり、二部問題では流量を U で割って保存する。
-/
namespace GM.Directed
open WM WM.Root WM.BinaryNear
open WM.Flow (Changes effect)
open FlowLP (Balanced LexOpt Prices CutCap)
open Finset
noncomputable section

abbrev Arc := WM.Edge (ℝ × ℝ)
abbrev Arcs := List Arc
def first (e : Arc) := (wt e).1
def second (e : Arc) := (wt e).2
def demand (d : Changes) (z : ℕ → ℝ) := effect z d
abbrev Bal (d : Changes) (l : Arcs) := Balanced src dst l.toFinset (demand d)
abbrev Best (d : Changes) (l : Arcs) := LexOpt src dst l.toFinset (demand d) first second

structure Shape (q : ℕ) (l : Arcs) : Prop where
  numbered : (l.map number).Nodup
  bounds : ∀ e ∈ l, number e < q ∧ src e < q ∧ dst e < q ∧ src e ≠ dst e
  count : l.length ≤ q

structure Ready (q : ℕ) (d : Changes) (l : Arcs) : Prop extends Shape q l where
  pos : 0 < q
  vertices : ∀ a ∈ d, a.1 < q
  size : d.length ≤ q
  feasible : ∃ x, Bal d l x
  cap : CutCap (demand d) (q^2)
  prices : ∃ p r, Prices src dst l.toFinset first second p r

def spare (e : Arc) : Item := (2*number e,number e,src e,0)
def used (e : Arc) : Item := (2*number e+1,number e,dst e,first e)
def rows (l : Arcs) := l.flatMap fun e => [spare e,used e]
def base (l : Arcs) : Changes := l.flatMap fun e =>
  [(Direct.left (number e),1),(Direct.right (src e),0-1)]
def unit (q : ℕ) : ℝ := (q:ℝ)*q
def changes (q : ℕ) (d : Changes) (l : Arcs) :=
  base l ++ d.map fun i => (Direct.right i.1,i.2/unit q)
def bank (L q : ℕ) (l : Arcs) : Leaves.Bank :=
  Trie.table (2*L) (l.map fun i => (address q (used i),second i))
def pull (y : Item → ℕ) (e : Arc) := y (used e)

variable {q L : ℕ} {d : Changes} {l : Arcs} {e f : Arc} {a : Item}

theorem unit_eq (q : ℕ) : unit q = ((q^2:ℕ):ℝ) := by simp [unit,sq]

theorem rows_length (l : Arcs) : (rows l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [rows,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons] at *
    omega

theorem changes_length (q : ℕ) (d : Changes) (l : Arcs) :
    (changes q d l).length = 2*l.length + d.length := by
  have he : (base l).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [base,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons] at *
      omega
  rw [changes,List.length_append,List.length_map,he]

theorem mem_rows : a ∈ rows l ↔ ∃ i ∈ l, a = spare i ∨ a = used i := by
  simp [rows]

theorem spare_mem (h : e ∈ l) : spare e ∈ rows l := mem_rows.mpr ⟨_,h,.inl rfl⟩
theorem used_mem (h : e ∈ l) : used e ∈ rows l := mem_rows.mpr ⟨_,h,.inr rfl⟩

theorem Shape.nd (h : Shape q l) : l.Nodup := h.numbered.of_map _

theorem Shape.row_ids (h : Shape q l) : ((rows l).map number).Nodup := by
  induction l with
  | nil => simp [rows]
  | cons i l ih =>
    have hn := List.nodup_cons.mp h.numbered
    have tail : Shape q l := ⟨hn.2,fun _ he => h.bounds _ (List.mem_cons_of_mem _ he),
      (Nat.le_succ _).trans h.count⟩
    have none (j : Arc) (hj : j ∈ l) : number j ≠ number i :=
      fun he => hn.1 (List.mem_map.mpr ⟨j,hj,he⟩)
    have limit (a : Item) (ha : a ∈ rows l) :
        number a ≠ 2*number i ∧ number a ≠ 2*number i+1 := by
      obtain ⟨j,hj,rfl|rfl⟩ := mem_rows.mp ha <;>
        have := none j hj <;> unfold number at * <;> simp only [used,spare,number] <;> omega
    change (2*number i :: (2*number i+1) :: (rows l).map number).Nodup
    rw [List.nodup_cons,List.nodup_cons]
    refine ⟨?_,?_,ih tail⟩
    · intro hm
      rcases List.mem_cons.mp hm with he|he
      · omega
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp he
      exact (limit j hj).1 eq
    · intro hm
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp hm
      exact (limit j hj).2 eq

theorem Shape.ends (h : Shape q l) : ∀ i ∈ rows l, src i < q ∧ dst i < q := by
  intro i hi
  obtain ⟨e,he,rfl|rfl⟩ := mem_rows.mp hi
  · exact ⟨(h.bounds e he).1,(h.bounds e he).2.1⟩
  · exact ⟨(h.bounds e he).1,(h.bounds e he).2.2.1⟩

theorem Shape.simple (h : Shape q l) : ((rows l).map (address q)).Nodup := by
  let G : Instance ℝ := ⟨q,q,rows l,h.row_ids,h.ends⟩
  apply List.Nodup.map_on _ (h.row_ids.of_map _)
  intro i hi j hj eq
  obtain ⟨hs,ht⟩ := (Parallel.address_eq (G:=G) hi hj).mp eq
  obtain ⟨e,he,cei⟩ := mem_rows.mp hi
  obtain ⟨f,hf,cfj⟩ := mem_rows.mp hj
  have en : src i = number e := by rcases cei with rfl|rfl <;> rfl
  have fn : src j = number f := by rcases cfj with rfl|rfl <;> rfl
  have same := List.inj_on_of_nodup_map h.numbered he hf (en.symm.trans (hs.trans fn))
  subst f
  rcases cei with rfl|rfl <;> rcases cfj with rfl|rfl
  · rfl
  · exact ((h.bounds _ he).2.2.2 ht).elim
  · exact ((h.bounds _ he).2.2.2 ht.symm).elim
  · rfl

theorem Shape.sum_rows (h : Shape q l) (w : Item → ℝ) :
    ∑ j ∈ (rows l).toFinset, w j = ∑ i ∈ l.toFinset, (w (spare i)+w (used i)) := by
  rw [List.sum_toFinset _ (h.row_ids.of_map _),List.sum_toFinset _ h.nd]
  clear h
  induction l with
  | nil => rfl
  | cons e l ih =>
    change w (spare e) + (w (used e) + ((rows l).map w).sum) = _
    rw [ih,List.map_cons,List.sum_cons,add_assoc]

theorem Shape.base_sum (h : Shape q l) (z : ℕ → ℝ) :
    effect z (base l) = ∑ e ∈ l.toFinset, gap z (spare e) := by
  rw [List.sum_toFinset _ h.nd]
  clear h
  induction l with
  | nil => rfl
  | cons i l ih =>
    change z (Direct.left (number i)) * 1 + (z (Direct.right (src i)) * (0-1) + effect z (base l)) = _
    rw [ih,List.map_cons,List.sum_cons]
    unfold gap front back spare
    simp only [src,dst]
    ring

theorem Shape.total (h : Shape q l) (hq : 0 < q) (z : ℕ → ℝ) :
    Trans.rhs (q^2) (changes q d l) z =
      (unit q) * ∑ e ∈ l.toFinset, gap z (spare e) + effect (z ∘ Direct.right) d := by
  rw [Trans.rhs,changes,Flow.effect_append,h.base_sum,← unit_eq,mul_add]
  congr 1
  have pos : unit q ≠ 0 := by unfold unit; positivity
  induction d with
  | nil => simp [effect]
  | cons a d ih =>
    change unit q * (z (Direct.right a.1)*(a.2/unit q) +
      effect z (d.map fun i => (Direct.right i.1,i.2/unit q))) =
      (z ∘ Direct.right) a.1*a.2 + effect (z ∘ Direct.right) d
    rw [mul_add,ih,Function.comp_apply]
    field_simp

end
end GM.Directed
