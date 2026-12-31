import Rank2.UniformElim.Priority
import Rank2.UniformElim.Tower

/-! Induction on the emitted programs. The two recursive calls are run
on the same inputs as in the rank proof, in particular the second one
is on the actual residual. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission Elim Run Matrix

variable {h w N b n H t v : ℕ} {B : Config}

def Prefers (p : Solve h w) (N b : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K)
    (M : Matrix (Fin h) (Fin w) K), Origin g N b M →
    Priority M ((p.code.run (height g) M).val.2)

theorem Prefers.result {p : Solve h w} (hp : Prefers p N b)
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {M : Matrix (Fin h) (Fin w) K} {r : ℕ} {P : Matrix (Fin w) (Fin h) K}
    (hm : Origin g N b M) (hr : Meets (p.code.run (height g) M) (r,P) t H) :
    Priority M P := by
  have ht := hp _ g _ hm
  rw [hr.1] at ht
  exact ht

theorem prefer_leaf : Prefers leaf N b := by
  intro K _ _ g M _
  constructor <;> intro i j e <;> rw [Subsingleton.elim i j] at e <;> exact (lt_irrefl _ e).elim

theorem prefer_flip {p : Solve h w} (hp : Prefers p N b) (hc : Correct p.code t N b H)
    (hn : 0 < n) (hi : h ≤ n) (hj : w ≤ n) : Prefers (flip p) N b := by
  intro K _ _ g M hm
  obtain ⟨r,P,hr,_⟩ := hc K g Mᵀ hm.transpose
  have he := (hp.result hm.transpose hr).transpose
  rw [transpose_transpose] at he
  have ha := Code.tr_meets g M hn (by simpa using hj) (by simpa using hi)
  have hb := Code.tr_meets g P hn (by simpa using hj) (by simpa using hi)
  have hs : Meets ((Code.fst : Code (Answer h w).w _).run (height g) (r,P)) r 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hv : Meets ((Code.snd : Code (Answer h w).w _).run (height g) (r,P)) P 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hx : ((flip p).code.run (height g) M).val = (r,Pᵀ) := by
    simp only [flip, code_seq, code_pair, code_tr, code_fst, code_snd]
    exact (Code.seq_meets (Code.seq_meets ha hr)
      (Code.pair_meets hs (Code.seq_meets hv hb))).1
  rw [hx]
  exact he

theorem prefer_split {q : Solve h w} {k : Kit h w} (hk : k.Valid v H)
    (hn : Bounds h w n N) (hc : Correct q.code t N b H) (hu : Prefers q N b) :
    Prefers (split k q) N b := by
  intro K _ _ g M hm
  have h₀ := halves_origin hm
  obtain ⟨r,P,hr,hp⟩ := hc K g _ h₀.top
  obtain ⟨s,Q,hs,hq⟩ := hc K g _ (h₀.next hp)
  have hp' := hu.result h₀.top hr
  have hq' := hu.result (h₀.next hp) hs
  have hai : Reads g top.code M (halves M).toRows₁ (13*(n*n)) 0 := by
    rw [code_top]
    exact Code.getRows_meets g M (Fin.castAdd h) id hn.pos hn.i hn.right
  have hbi := residual_ok hk hn h₀ hp
  have hc' := combine_ok hk hn h₀ hp hq
  have hx : ((split k q).code.run (height g) M).val =
      (r+s,append (Elim.merge (halves M).toRows₁ P (halves M).toRows₂ Q)) :=
    (Code.keep_meets (Code.seq_meets hai hr)
      (Code.keep_meets (Code.seq_meets hbi hs) hc')).1
  rw [hx]
  exact hp'.merge hq' hp

theorem prefer_charge {p : Solve h w} (a : ℕ) (hp : Prefers p N b) :
    Prefers (p.charge a) N b := by
  simp only [Prefers, code_charge]
  exact hp

theorem prefer_tower {C : ℕ} {f : ℕ → ℕ} (hp : Products B C f)
    (t : ℕ) (hn : 2^t ≤ N) (b : ℕ) : Prefers (tower B t).prog N b := by
  induction t with
  | zero => exact prefer_charge _ prefer_leaf
  | succ t ih =>
    let m := (tower B t).side
    let n := m+m
    let p := (tower B t).prog
    have hm : m = 2^t := dyadic_size B t
    have hd : n = 2^(t+1) := by unfold n; rw [hm,pow_succ,mul_two]
    have hm' : m ≤ n := Nat.le_add_right ..
    have hn' : 0 < n := by rw [hd]; positivity
    have hnN := hd.le.trans hn
    have hmN := hm.ge.trans (hm'.trans hnN)
    have h₀ := (dyadic_ok hp t hmN b).1
    obtain ⟨hk,_⟩ := hp.kit_ok hn' hm' hm' hnN
    obtain ⟨hl,_⟩ := hp.kit_ok hn' hm' le_rfl hnN
    have b₁ : Bounds m m n N := ⟨hn',by simp [n],by simpa using hm',hnN⟩
    have b₂ : Bounds m n n N := ⟨hn',by simp [n],by simp,hnN⟩
    have h₁ := split_ok hk b₁ h₀
    have h₂ := flip_correct h₁ hn' le_rfl hm'
    have h₃ := prefer_split hk b₁ h₀ (ih hmN)
    have h₄ := prefer_flip h₃ h₁ hn' le_rfl hm'
    have h₅ := prefer_split hl b₂ h₂ h₄
    rw [tower]
    simp only [next]
    exact prefer_charge 4 h₅

end Rank2.UniformElim
