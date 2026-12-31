import Rank2.Reach.Center

/-! Rank and regularity are merged. The selected point is in the
original alphabet, even when the incoming point was not. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix Unit (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) Unit K} {x y : Fin m → K}
local notation "T" => Line m
open Internal
open Code Elim
variable {G b h n p t r v : ℕ} [DecidableEq K] {g : Gauge K}
  {z : Fin d → K} {P Q : ℕ[X]}

abbrev AskTrial (d m : ℕ) := Both (Ask d m) (Trial d m)
abbrev Align (m d : ℕ) := Merge.Many d m 2 2

def repeatBase (d : ℕ) (q : PivotCode m) : Code (AskTrial d m) (Table (Fin 2) (Merge.Base m 2)) :=
  .tab fun i => if i = 0 then .pair (origin m _) (.seq (.seq .fst .snd) (.seq .snd .fst))
    else .pair (.seq .snd .snd) (.seq .snd (center d q))

def resolve (q : Core d m) (e : PivotCode m) (p : Align m d) : Code (Ask d m) (Point m) :=
  (query q).keep (.seq (.pair (.seq .fst .fst) (repeatBase d e)) p)

variable {a : Pack m K} {e : PivotCode m} {p' : Align m d} {q : Core d m}

def repeatH (m G h : ℕ) := h+centerH m G h+2

theorem repeat_ok (hw : Big m w) (he : Gauss e t (4*dim m) (G*(4*dim m)))
    (ha : Low g h (Trial d m) ((z,a),x)) (hb : Small g h B) (A : Matrix Unit T K) (D : Matrix T Unit K) :
    ∃ r R, Cost g (repeatBase d e) ((z,A,B,D),(z,a),x) (charts a B x R) (24*w+2*t+4)
      (repeatH m G h) ∧ Pivot (atPoint a (Support.all m) x) r R := by
  obtain ⟨r,R,hc,hr⟩ := center_ok hw he ha
  let u : AskTrial d m K := ((z,A,B,D),(z,a),x)
  have h₁ : Cost g (.seq (.seq .fst .snd) (.seq .snd .fst) : Code (AskTrial d m) _) u B 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hb⟩
  have h₂ := Cost.snd (A:=Ask d m) (z,A,B,D) ha
  have h₃ := origin_ok (m:=m) hw g (W:=AskTrial d m) u
  refine ⟨r,R,Cost.weaken (Cost.table (w:=12*w+t) fun i => ?_) ?_ le_rfl,hr⟩
  · unfold charts
    split
    · exact (h₃.pair h₁).weaken (by omega) (by unfold repeatH; omega)
    · exact (h₂.right.pair (h₂.seq hc)).weaken (by omega) (by unfold repeatH; omega)
  · rw [Fintype.card_fin]; omega

def resolveH (P Q : ℕ[X]) (d m G h : ℕ) :=
  let v := queryH P d m h
  let r := repeatH m G v
  r+Q.eval (h+r+m+2)

theorem resolve_ok (hw : Big m w) (hq : Stage.Achieves q 2 0 r P)
    (he : Gauss e t (4*dim m) (G*(4*dim m))) (hp : Merge.Aligns p' v Q)
    (hz : Stage.Alphabet g h z) (ha : Low g h (Triple m) (A,B,D)) :
    ∃ y, Cost g (resolve q e p') (z,A,B,D) y (29*w+r+2*t+4+v) (resolveH P Q d m G h) ∧
      (∀ i, y i ∈ Set.range z) ∧ regular B (scales y) ∧
        Stage.Close (pack A B D) (Support.all m) y 0 := by
  obtain ⟨x,hx,he'⟩ := query_ok hw hq hz ha
  have hj : h ≤ queryH P d m h := by unfold queryH; omega
  obtain ⟨l,R,hc,hr⟩ := repeat_ok hw he hx.low
    ((show Small g h B from ha.2.1).mono hj) A D
  let a := pack A B D
  let k := repeatH m G (queryH P d m h)
  have h₁ : ∀ i, Merge.Bounded g k (charts a B x R i) :=
    fun i => hc.low i
  obtain ⟨y,hy,hs,hv⟩ := hp K g h k z _ hz h₁
  have h₂ : Cost g p' (z,charts a B x R) y v (resolveH P Q d m G h) := by
    have hk : h ≤ k := by unfold k repeatH; omega
    refine ⟨hy.weaken le_rfl (Nat.le_add_left _ k),?_⟩
    intro i
    obtain ⟨j,hj'⟩ := hs i
    rw [← hj']
    exact (hz.2 j).trans (by change _ ≤ k+_; omega)
  have h₃ : Cost g (.seq .fst .fst : Code (AskTrial d m) (Point d))
      ((z,A,B,D),(z,a),x) z 0 h := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz.2⟩
  refine ⟨y,(hx.keep ((h₃.pair hc).seq h₂)).weaken (by omega) ?_,hs,success he' hr hv⟩
  change max _ (max (max _ k) _) ≤ k + _
  have hi : queryH P d m h ≤ k := by unfold k repeatH; omega
  unfold resolveH
  dsimp
  unfold k
  unfold k at hi
  omega

end Rank2.Reach
