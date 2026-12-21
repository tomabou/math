import WLMI.Weights.Quantile

/-! # The zero-exception case by a single partition with no cuts -/
noncomputable section
namespace WLMI.Ball
open Finset Real
variable {K : Type} [Field K] [DecidableEq K] {m n J : ℕ}
  {G : Graph m n} {w : Wt n}

def unit (n : ℕ) : Wt n := fun _ => 1
def large (m n : ℕ) : ℝ := 4*((m:ℝ)+n+1)
def tiny (m n : ℕ) := 1/large m n
def reach (m n : ℕ) := large m n * large m n

theorem large_pos (m n : ℕ) : 0 < large m n := by unfold large; positivity

theorem full_rate (m n : ℕ) : Rate m (unit n) (reach m n) (tiny m n) := by
  have ha := large_pos m n
  refine ⟨div_pos one_pos ha,mul_nonneg ha.le ha.le,fun _ => zero_le_one,?_⟩
  rw [tiny,reach,← mul_assoc,div_mul_cancel₀ _ ha.ne',one_mul]
  apply le_trans _ (add_one_le_exp _)
  simp [stock,unit,large]; linarith

theorem cheap (m n : ℕ) :
    tiny m n*stock m (unit n) + (∑ e, unit n e)/reach m n < 1 := by
  have ha := large_pos m n
  have hb : 1 ≤ large m n := by unfold large; linarith
  simp only [tiny,unit,stock,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have he : large m n ≤ reach m n := le_mul_of_one_le_right ha.le hb
  apply lt_of_le_of_lt (add_le_add le_rfl
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) ha he))
  rw [one_div,inv_mul_eq_div,← add_div,div_lt_iff₀ ha]
  unfold large; linarith

variable (P : Engine K m n J) (i : Fin n)

def tree (G : Graph m n) (w : Wt n) : Result m :=
  let f := P.split ((G,w,unit n),incident G,tiny m n)
  let v := select i (G,w,unit n) f (reach m n)
  (coord v.2.1, v.2.2.2)

theorem tree_ok : Quantile G w 0 J (tree P i G w) := by
  let f := P.split ((G,w,unit n),incident G,tiny m n)
  let e := biggest i (score G w (unit n) f (reach m n))
  let d := score G w (unit n) f (reach m n) e
  have hf : Done G w (unit n) (reach m n) (tiny m n) f := P.proof (full_rate ..)
  change Quantile G w 0 J (coord f,d)
  refine ⟨⟨?_,?_,fun {_} ha hw => hf.coord_le ha hw⟩,?_⟩
  · unfold d score; simp only; split <;> simp
  · have hx := (hf.misses_le (full_rate m n).aux
      (mul_pos (large_pos m n) (large_pos m n)) i).trans_lt (cheap m n)
    change ((misses G w (coord f) d).card:ℝ) < 1 at hx
    have : (misses G w (coord f) d).card < 1 := by exact_mod_cast hx
    change (misses G w (coord f) d).card ≤ _
    omega
  · intro hd x
    obtain ⟨j,_,hj⟩ := (hf.witness (e:=e) hd).2 x
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

open Model Model.Build
variable {X : Type}

def largeCode (m n : ℕ) : Build K (fun _ : X => large m n) (300*(m+n+1)) := by
  apply Build.limit
  · refine (rt (indexCost 4) (radd (radd (indexCost m) (indexCost n)) (atom .one))).equal ?_
    intro x; unfold large; norm_num
  · omega

def prepareCode :
    Build K (fun z : Graph m n × Wt n =>
      (((z.1,z.2,unit n),incident z.1,tiny m n) : Supply m n)) (1000*(m+1)*(n+1)) := by
  apply Build.limit
  · exact pair (pair (atom .fst) (pair (atom .snd)
      (table (f:=fun _ => unit n) (atom .one))))
      (pair ((atom .fst).seq incidentCode) (rd (atom .one) (largeCode m n)))
  · ring_nf; omega

def treeCode :
    Build K (fun z : Graph m n × Wt n => tree P i z.1 z.2)
      (2000*(m+1)*(n+1)+50000000*(m+n+1)*(J+1)) := by
  apply Build.limit
  · exact (((pair (pair (atom .fst) (pair (atom .snd)
      (table (f:=fun _ : Graph m n × Wt n => unit n) (atom .one))))
      (pair (prepareCode.seq P.code) (rt (largeCode m n) (largeCode m n)))).seq
        (selectCode i)).seq (pair ((atom .snd).proj₁.seq coordCode) (atom .snd).proj₂.proj₂))
  · ring_nf; omega

end WLMI.Ball
