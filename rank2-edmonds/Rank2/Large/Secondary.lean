import Rank2.Large.Joint
import Rank2.Large.ClaimLists

/-! Compiled projections, corrected denominators, and the full secondary input. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [Online.Address J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}
  {N w H : ℕ} {k : Scheme N w H G}
  {V : Wire} {ξ : V K}


namespace Secondary
variable {F : Finset (Line m)}

def lhs (m : ℕ) (I J : Type) : Code (Original m I J) (Mat I (Line m)) := .fst
def pole (m : ℕ) (I J : Type) : Code (Original m I J) (Mat (Line m) (Line m)) := .seq .snd .fst
def rhs (m : ℕ) (I J : Type) : Code (Original m I J) (Mat (Line m) J) := .seq .snd .snd

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] in
theorem reads (k : Scheme N w H G) (hd : D.Small g b) :
    k.Done g b D.data (lhs m I J) D.L 0 ∧
    k.Done g b D.data (pole m I J) D.C 0 ∧
    k.Done g b D.data (rhs m I J) D.R 0 :=
  ⟨Done.start k ⟨rfl,le_rfl,le_rfl⟩ hd.1,Done.start k ⟨rfl,le_rfl,le_rfl⟩ hd.2.1,
    Done.start k ⟨rfl,le_rfl,le_rfl⟩ hd.2.2⟩

def part (F : Finset (Line m)) (p : Code V (Mat I (Line m))) :=
  p.seq (Code.getRows id ((↑) : F → Line m))

def inverse (k : Scheme N w H G) (F : Finset (Line m)) (J : Type) :
    Code (Original m I J) (Mat F I) := k.pinv (part F (lhs m I J))

def correction (k : Scheme N w H G) (F : Finset (Line m)) (I J : Type) [Fintype I] [Online.Address I] :
    Code (Original m I J) (Mat (Line m) (Line m)) :=
  minus (pole m I J) (k.times (k.times (part F (pole m I J)) (inverse k F J)) (lhs m I J))

def build (k : Scheme N w H G) (A F : Finset (Line m)) (I J : Type)
    [Fintype I] [Online.Address I] [DecidableEq I] : Code (Original m I J) (Original m I A) :=
  let e := inverse (I := I) k F J
  let l := lhs m I J
  let c := pole m I J
  .pair (k.times (minus (ident I) (k.times (part F l) e)) l)
    (.pair (correction k F I J)
      (minus (part A c) (k.times (k.times (part F c) e) (part A l))))

def code (k : Scheme N w H G) (a : Named m r) (I J : Type) [Fintype I] [Online.Address I] [DecidableEq I] :
    Code (Original m I J) (Original m I a.A) :=
  (ClaimIndex.fixed a).route fun F => build k a.A F I J

theorem sub_size (F : Finset (Line m)) (hm : Fintype.card (Line m) ≤ N) :
    Fintype.card F ≤ N :=
  (Fintype.card_coe _).le.trans ((card_le_univ F).trans hm)

omit [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J] in
theorem correction_ok (k : Scheme N w H G) (hd : D.Small g b)
    (hi : Fintype.card I ≤ N) (hm : Fintype.card (Line m) ≤ N)
    (hf : (cols D.L).Good F) :
    ∃ E : Matrix F I K, E * pick D.L F = 1 ∧
      k.Done g b D.data (inverse k F J) E 2 ∧
      k.Done g b D.data (correction k F I J) (corrected D.C D.L F E) 6 := by
  have hv := sub_size F hm
  obtain ⟨hl,hc,_⟩ := reads k hd
  have hL : k.Done g b D.data (part F (lhs m I J)) (pick D.L F) 1 := hl.take hi hv
  have hC : k.Done g b D.data (part F (pole m I J)) (pick D.C F) 1 := hc.take hm hv
  obtain ⟨_,E,hE,he⟩ := hL.pivot hi hv
  have hr : (pick D.L F).rank = Fintype.card F :=
    (cols_r D.L F).symm.trans (hf.trans (Fintype.card_coe _).symm)
  exact ⟨E,left_full he hr,hE,hc.sub (((hC.mul hE hm hv hi).mul hl hm hi hm)) hm hm⟩

omit [Fintype J] [Online.Address J] [DecidableEq J] in
theorem code_ok (k : Scheme N w H G) (hd : D.Small g b)
    (hi : Fintype.card I ≤ N) (hm : Fintype.card (Line m) ≤ N)
    (hf : (cols D.L).Good a.F) :
    ∃ E : Matrix a.F I K, E * pick D.L a.F = 1 ∧
      (secondary D a E).Small g (roof N H G b 8) ∧
      Meets ((code k a I J).run (height g) D.data) (secondary D a E).data
        (24*w) (roof N H G b 8) := by
  obtain ⟨E,hE,he,hC⟩ := correction_ok k hd hi hm hf
  obtain ⟨hl,hc,_⟩ := reads k hd
  have hv := sub_size a.F hm
  have hu := sub_size a.A hm
  have hlF := hl.take (f := id) (q := ((↑) : a.F → Line m)) hi hv
  have hcF := hc.take (f := id) (q := ((↑) : a.F → Line m)) hm hv
  have hlA := hl.take (f := id) (q := ((↑) : a.A → Line m)) hi hu
  have hcA := hc.take (f := id) (q := ((↑) : a.A → Line m)) hm hu
  have hL := (((ident_ok k g b D.data hi).sub (hlF.mul he hi hv hi) hi hi).mul hl hi hi hm)
  have hR := hcA.sub ((hcF.mul he hm hv hi).mul hlA hm hi hu) hm hu
  have h₁ := (hL.atMost (show _ ≤ 8 by decide)).expr
  have h₂ := (hC.atMost (show _ ≤ 8 by decide)).expr
  have h₃ := (hR.atMost (show _ ≤ 8 by decide)).expr
  refine ⟨E,hE,⟨h₁.2,h₂.2,h₃.2⟩,?_⟩
  have h₄ := ClaimIndex.fixed_ok k hm a (height g) (W := Original m I J) D.data
  have hw : Meets ((build k a.A a.F I J).run (height g) D.data) (secondary D a E).data
      (21*w) (roof N H G b 8) := by
    have hv := roof_mono N H G b (by decide : 6 ≤ 8)
    have hw := roof_mono N H G b (by decide : 7 ≤ 8)
    exact (pair_meets hL.expr.1 (pair_meets hC.expr.1 hR.expr.1)).weaken
      (by omega) (max_le hw (max_le hv le_rfl))
  exact (h₄.route (f := fun F => build k a.A F I J) hw).weaken (by omega) (by omega)

end Secondary
end Rank2.Large.Batch
