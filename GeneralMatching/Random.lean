import GeneralMatching.Schedule

/-! §3.1　各桁で二倍して一ビットを足す。乱数一個は 40 log₂ R ビット、
得られる分布は {1,…,R^40} 上の一様分布。 -/
namespace GM.Coins
open WM.Machine WM.Machine.Code
noncomputable section

def asNat (l : List Bool) := l.foldr (fun b a => a+a+(if b then 1 else 0)) 0
def scalar (l : List Bool) : ℝ :=
  l.foldr (fun b a => a+a+(if b then 1 else 0)) 0 + 1
def read (r : Row) := r.map scalar

theorem scalar_eq (l : List Bool) : scalar l = (asNat l:ℝ)+1 := by
  unfold scalar asNat
  congr 1
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [ih]

theorem asNat_lt (l : List Bool) : asNat l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    rw [List.length_cons,pow_succ]
    change asNat l + asNat l + _ < _
    split <;> omega

theorem unique {l r : List Bool} (h : l.length = r.length) (he : asNat l = asNat r) :
    l = r := by
  induction l generalizing r with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons b l ih =>
    cases r with
    | nil => simp at h
    | cons c r =>
      rw [List.length_cons,List.length_cons] at h
      change asNat l+asNat l+(if b then 1 else 0) =
        asNat r+asNat r+(if c then 1 else 0) at he
      cases b <;> cases c <;> simp only [if_true,Bool.false_eq_true,if_false] at he
      all_goals first | omega | exact congrArg _ (ih (by omega) (by omega))

variable {G : Graph}

def wordValue (w : Word G) : Fin (radius G^40) :=
  ⟨asNat (List.ofFn w),by
    have h := asNat_lt (List.ofFn w)
    rw [← word_count,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rw [List.length_ofFn] at h
    exact h⟩

theorem word_injective (G : Graph) : Function.Injective (@wordValue G) := by
  intro u v h
  exact List.ofFn_injective (unique (by simp) (congrArg Fin.val h))

def drawValue (r : Draw G) (i : Slots G) : ℝ := (wordValue (r i) : ℕ) + (1:ℝ)

theorem draw_bounds (r : Draw G) (i : Slots G) :
    1 ≤ drawValue r i ∧ drawValue r i ≤ (radius G:ℝ)^40 := by
  unfold drawValue
  exact ⟨le_add_of_nonneg_left (by positivity), by exact_mod_cast (wordValue (r i)).isLt⟩

theorem read_correct (r : Draw G) : read (row r) = List.ofFn (drawValue r) := by
  simp only [read,row,rows,List.map_ofFn,Function.comp_def,scalar_eq]
  rfl

namespace P
def bit : Code ℝ (fun x : List Bool × ℝ × Bool => x.2.1+x.2.1+(if x.2.2 then 1 else 0)) :=
  (arg.snd.fst.binary arg.snd.fst .plus).binary
    (.branch arg.snd.snd (.atom .one) (.atom .zero)) .plus

def scalar : Code ℝ Coins.scalar :=
  (arg.backward (atom .zero) bit).binary (atom .one) .plus

def read : Code ℝ Coins.read := arg.map (arg.snd.seq scalar)

theorem scalar_time_bound (l : List Bool) : scalar.time l ≤ 60*l.length+14 := by
  unfold scalar binary
  have h := backward_le (W:=ℝ) (arg (Γ:=List Bool)) (atom .zero) bit l 35
    (by intros; unfold bit; scalar_time; split <;> omega)
  scalar_time
  simp only [arg,time_atom,WM.Machine.Op.steps] at h
  omega

theorem read_time (r : Draw G) :
    read.time (row r) ≤ (65+60*digits G)*(2*G.n+G.m)+7 := by
  unfold read
  apply le_trans (map_le _ _ _ (22+60*digits G) ?_)
  · simp only [arg,time_atom,WM.Machine.Op.steps,row,rows,List.length_ofFn]
    exact le_of_eq (by ring)
  · intro l hl
    have he : l.length = digits G := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact List.length_ofFn
    have hb := scalar_time_bound l
    rw [he] at hb
    scalar_time
    omega
end P
end
end GM.Coins
