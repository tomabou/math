import WLMI.BodyHeight.Iteration
import WLMI.BodyHeight.Buffers
import WLMI.BodyHeight.Plan

/-! # The generated fitters, with the supplied engine separated out -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits Model WLMI.Flag
variable {w : Fin n → ℚ} {u d m q J b t : ℕ} {K : Type} [Field K] [DecidableEq K]
  {P : Ball.Engine K m q J}

theorem constant_supply {a b c : Twin.Tree}
    (ha : Tame w u d a) (hb : Tame w u d b) (hc : Factor w u 6 c) (hd : 6 ≤ d)
    (hp : EngineSafe w u d P) :
    Tame w u d (.seq (.pair a (.pair b c)) (tree P.code.program)) := by
  intro x
  let L := ev a x ++ ev b x
  have h := hc.after L x
  have hs : Segment w u d L := Segment.append (ha x) (hb x)
  have hpre : Segment w u d (ev (.pair a (.pair b c)) x) := by
    rw [ev_pair,ev_pair,←List.append_assoc]
    exact h.safe hd hs
  change Segment w u d (ev (.seq _ _) x)
  rw [ev_seq]
  apply hp _ _ hpre
  rw [ev_pair,ev_pair,←List.append_assoc,out_pair,out_pair]
  exact (h.mono hd).result

theorem spanning (i : Fin q) (hd : 6 ≤ d) (hp : EngineSafe w u d P) :
    Tame w u d (tree (Ball.treeCode P i).program) := by
  have h := large_factor (K:=K) (X:=Ball.Graph m q × Wt q) (w:=w) (u:=u) m q
  have g := (one.pair (h.step .rinv)).step .rtimes
  apply Tame.seq
  · apply Tame.seq _ (select_tame (K:=K) (m:=m) i)
    apply Tame.pair
    · exact plain_tame rfl
    · apply Tame.pair
      · apply constant_supply _ _ g hd hp <;> exact plain_tame rfl
      · exact ((h.pair h).step .rtimes).tame.mono (by omega)
  · exact plain_tame rfl

theorem compiled {g : Ball.Graph (q+q) q → Wt q → Ball.Result (q+q)}
    (B : Build K (fun z : Ball.Graph (q+q) q × Wt q => g z.1 z.2) t)
    (hg : ∀ G w, Ball.Quantile G w b J (g G w))
    (ha : 10000*(q+1)^2+t ≤ graphTime q b J)
    (h : Tame w u d (tree B.program)) :
    Tame w u d (tree (Flag.compileFit B hg ha).code.program) := by
  apply Tame.seq
  · exact plain_tame rfl
  · apply Tame.seq
    · apply Tame.pair
      · exact plain_tame rfl
      · apply Tame.seq _ h
        exact plain_tame rfl
    · exact plain_tame rfl

def GeneratedEngines (w : Fin n → ℚ) (u d : ℕ) (K : Type) [Field K] [DecidableEq K]
    (m q J : ℕ) : Prop :=
  ∀ (hm : 0 < m) (hn : 0 < q) (hm' : m ≤ 2^J) (hn' : q ≤ 2^J),
    EngineSafe w u d (Ball.engine (K:=K) J hm hn hm' hn')

theorem fit_generated (hn : 0 < q) (hb : b ≤ 2*q) (hj : q+q+q ≤ 2^J) (hp : 0 < J)
    (hd : 6 ≤ d) (he : GeneratedEngines w u d K (q+q) q J) :
    Tame w u d (tree (Flag.fitter (K:=K) hn hb hj hp).code.program) := by
  have hsize : q+1 ≤ 2*q := by omega
  have hh := Nat.pow_le_pow_left hsize 2
  by_cases ht : b = 0
  · subst b
    let P : Ball.Engine K (q+q) q J := Ball.engine J (by omega) hn (by omega) (by omega)
    refine compiled (g:=Ball.tree P ⟨0,hn⟩) (Ball.treeCode P ⟨0,hn⟩)
      (fun _ _ => Ball.tree_ok P _) ?_ (spanning _ hd (he _ _ _ _))
    have ht := Nat.mul_le_mul hsize hsize
    have hx := Nat.mul_le_mul (show q+q+q+1 ≤ 4*q by omega) (Nat.le_self_pow (by decide : 2≠0) (J+1))
    have hh' := Nat.mul_le_mul (show q+q+1 ≤ 3*q by omega) hsize
    unfold graphTime
    ring_nf at ht hx hh' hh ⊢
    omega
  · have hs : Ball.Sizes (q+q) q b J := ⟨hn,by omega,by omega,hj,hp⟩
    let F : Ball.Device K (q+q) q b J := Ball.device (by omega) hs
    unfold Flag.fitter
    dsimp only
    rw [dite_eq_right ht]
    refine compiled (g:=F.out) F.code F.spec ?_ ?_
    · exact quantile ⟨0,hn⟩ b (Nat.mul_pos (Nat.mul_pos (by decide) hs.budget) hs.room)
        hd (he (by omega) hn (by omega) (by omega))
        (flags (balanced J hn (by omega)))

end WLMI.BodyHeight
