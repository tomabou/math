import Rank2.Merge.Pick

/-! Determinants in consecutive positions and neutral padding. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Fast Polynomial Code
variable {P : ℕ[X]}

def columnKey (i : Fin t) (j : Fin (u+1)) (p : Pos r) : Key t u r :=
  Fin.cases (.gate i (decide (p.1 = 0 ∧ p.2 = 0)))
    (fun j => .item i (j,p.1,p.2)) j

def key (t u : ℕ) (l : Fin n) (p : Pos r) : Key t u r :=
  if h : l.val < t*(u+1) then
    let ij := finProdFinEquiv.symm (⟨l.val,h⟩ : Fin (t*(u+1)))
    columnKey ij.1 ij.2 p
  else .idle (decide (p.1 = p.2))

def columns (t c u r n : ℕ) : Code (Rows t c u r) (Table (Fin n) (Tile r (Test.size c))) :=
  .tab fun i => .tab fun p => load c (key t u i p)

def columnW (r c : ℕ) := (r+1)*(r+1)*(loadW c+2)+2

theorem word_pad {F : Type} [Monoid F] (f : Fin m → F) (b : Fin n → F)
    (hm : m ≤ n)
    (hb : ∀ i, b i = if h : i.val < m then f ⟨i.val,h⟩ else 1) : word b = word f := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [word,List.ofFn_add,List.prod_append]
  have h₁ : (fun i : Fin m => b (Fin.castLE (Nat.le_add_right m l) i)) = f := by
    funext i
    rw [hb]
    simp
  have h₂ : (List.ofFn fun i : Fin l => b (Fin.natAdd m i)).prod = 1 := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    rw [hb]
    simp
  rw [h₁,h₂,mul_one]; rfl

variable [DecidableEq K] (a : Fin t → Chart 1 c u r K)

def strip (a : Fin t → Chart 1 c u r K) (i : Fin t) (j : Fin (u+1)) : Sq r K[X] :=
  tile (fun p => val (load c (columnKey i j p)) a)

theorem strip_ok (i : Fin t) :
    word (strip a i) = (Matrix.single 0 0 (denom (a i).1) : Sq r K[X]) * word (nw (a i)) := by
  rw [word,List.ofFn_succ,List.prod_cons]
  congr 1
  · apply Matrix.ext
    intro j k
    change poly (val (load c (.gate i (decide (j = 0 ∧ k = 0)))) a) = _
    rw [load_gate,Matrix.single_apply]
    apply if_congr _ rfl rfl
    rw [decide_eq_true_eq]
    exact and_congr eq_comm eq_comm

theorem columns_ok (hn : t*(u+1) ≤ n) :
    ribbon (val (columns t c u r n) a) 0 0 = ∏ i, cert (a i) := by
  let f (i : Fin (t*(u+1))) := strip a (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have hb (i : Fin n) : tile (val (columns t c u r n) a i) =
      if h : i.val < t*(u+1) then f ⟨i.val,h⟩ else 1 := by
    split
    next h =>
      simp only [f,strip,columns,val_tab,key,h,↓reduceDIte]
    next h =>
      apply Matrix.ext
      intro j k
      simp only [columns,tile,of_apply,val_tab,key,h,↓reduceDIte,load]
      rw [fixed_value,Matrix.one_apply]
      simp
  rw [ribbon,word_pad f _ hn hb,group_word]
  simp only [f,Equiv.symm_apply_apply,strip_ok]
  exact separate (fun i => word (nw (a i))) (fun i => denom (a i).1)

theorem columns_cost (n : ℕ) (ha : ∀ i, Good g h (a i)) :
    Cost g (columns t c u r n) a (val (columns t c u r n) a) (n*columnW r c)
      (loadW c*(h+1)) := by
  have hc := Cost.table (fun i : Fin n => Cost.table (fun j : Pos r =>
    load_ok a ha (key t u i j)))
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin] at hc
  exact hc

end Rank2.Merge
