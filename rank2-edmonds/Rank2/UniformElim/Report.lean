import Rank2.UniformElim.Execute
import Rank2.UniformElim.Marks

/-! Simultaneous rank, selected inverse, and two masks, with a shared
budget for program construction and execution. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission Run

abbrev Report (h w : ℕ) :=
  Shape.pair (Answer h w) (.pair (Flags h) (Flags w))

def labeled (B : Config) (n h w : ℕ) : Emit (Grid h w) (Report h w) :=
  (build B n h w).seq (pair arg (snd.seq (marks h w)))

variable {B : Config} {h w n t N H b C : ℕ} {K : Type} [Field K] [DecidableEq K]
  {D s : ℝ}

def Labeled (p : Emit (Grid h w) (Report h w)) (t N H : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ)
    (M : Matrix (Fin h) (Fin w) K), Small g b M →
    ∃ (r : ℕ) (P : Matrix (Fin w) (Fin h) K) (u : Fin h → Bool) (v : Fin w → Bool),
      Meets (p.code.run (height g) M) ((r,P),u,v) t (Elim.limit N b H) ∧
      Selected M r P u v

theorem labeled_ok (ht : Elim.Gauss (build B n h w).code t N H) :
    Labeled (labeled B n h w) (t + (h*(6*w+3) + w*(6*h+3))) N H := by
  intro K _ _ g b M hm
  obtain ⟨r,P,hp,hr⟩ := ht K g b M hm
  refine ⟨r,P,_,_,?_,selected hr⟩
  have ha : Meets ((Code.arg : Code (Answer h w).w _).run (height g) (r,P))
      (r,P) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hb : Meets ((Code.snd : Code (Answer h w).w _).run (height g) (r,P))
      P 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hz := Code.seq_meets hb (marks_ok (height g) P)
  exact (Code.seq_meets hp (Code.pair_meets ha hz)).weaken (by omega) (by omega)

theorem Solves.labeled (hp : Solves B C D s) (hs : 2 ≤ s) (hn : 0 < n)
    (hi : h ≤ n) (hj : w ≤ n) :
    let p := labeled B n h w
    ∃ t, Labeled p t (4*n) (C*(4*n)) ∧ ((p.work+t:ℕ):ℝ) ≤ (D+66)*(n:ℝ)^s := by
  obtain ⟨u,hu,hv⟩ := hp n hn h w hi hj
  refine ⟨_,labeled_ok hu,?_⟩
  have ha : h*w ≤ n*n := Nat.mul_le_mul hi hj
  have hb := Nat.le_mul_of_pos_right n hn
  have hc : 1 ≤ n*n := Nat.mul_pos hn hn
  have h₀ := marks_work h w
  have hload : (Rank2.UniformElim.labeled B n h w).work + (u + (h*(6*w+3) + w*(6*h+3))) ≤
      ((build B n h w).work+u)+66*(n*n) := by
    change (build B n h w).work + (1+(1+(marks h w).work+1)+1)+1 + _ ≤ _
    have he : h*(11*w+7)+w*(11*h+7)+7 + 5 + (h*(6*w+3)+w*(6*h+3)) =
        34*(h*w)+10*h+10*w+12 := by ring
    omega
  apply (Nat.cast_le.mpr hload).trans
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, add_mul]
  exact add_le_add hv (mul_le_mul_of_nonneg_left (Elim.square_le hn hs) (by norm_num))

def report (B : Config) (n : ℕ) (f : K → ℕ) (M : Array2 K h w) :
    Run ((ℕ × Array2 K w h) × Vector Bool h × Vector Bool w) :=
  let p := labeled B n h w
  let z := p.tape.exec f M
  ⟨z.val,p.work+z.work,z.peak⟩

theorem Solves.report (hp : Solves B C D s) (hs : 2 ≤ s) (hn : 0 < n)
    (hi : h ≤ n) (hj : w ≤ n) {g : Gauge K} {M : Array2 K h w}
    (hm : Small g b (graph M)) :
    let z := report B n (height g) M
    Selected (graph M) z.val.1.1 (graph z.val.1.2) z.val.2.1.get z.val.2.2.get ∧
      (graph M).rank = z.val.1.1 ∧
      (z.work:ℝ) ≤ (D+66)*(n:ℝ)^s ∧ z.peak ≤ Elim.limit (4*n) b (C*(4*n)) := by
  obtain ⟨t,ht,hc⟩ := hp.labeled hs hn hi hj
  obtain ⟨v,P,x,y,⟨hx,hw,hh⟩,hsel⟩ := ht K g b (graph M) hm
  let p := Rank2.UniformElim.labeled B n h w
  obtain ⟨ha,hu,hz⟩ := Tape.agrees (height g) p.tape M
  let z := Rank2.UniformElim.report B n (height g) M
  have he : ((z.val.1.1, graph z.val.1.2), z.val.2.1.get, z.val.2.2.get) =
      ((v,P),x,y) := ha.trans hx
  have ht' : z.work ≤ p.work+t := Nat.add_le_add_left (hu.le.trans hw) _
  refine ⟨?_,?_,(Nat.cast_le.mpr ht').trans hc,hz.le.trans hh⟩
  · obtain ⟨⟨hv,hP⟩,hu,hv'⟩ := (by simpa only [Prod.mk.injEq] using he :
      (z.val.1.1 = v ∧ graph z.val.1.2 = P) ∧ z.val.2.1.get = x ∧ z.val.2.2.get = y)
    rw [hv,hP,hu,hv']
    exact hsel
  · obtain ⟨f,e,hm,_⟩ := hsel
    have hv : z.val.1.1 = v := congrArg (fun t => t.1.1) he
    exact hm.rank.trans hv.symm

end Rank2.UniformElim
