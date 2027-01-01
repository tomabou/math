import WLMI.Trials.Single

/-! # Sharing the padding and keeping the two objective trials independent -/
noncomputable section
namespace WLMI.Uniform
open LV Border Dummy Model
variable {K : Type} [Field K] [DecidableEq K] {r n t b l d a v : ℕ}
  (E₀ : Gauss.Rect K r r a) (R : MM.Product K r (Dummy.size r n) r v)
  (B : Book r (Dummy.size r n) l b t) (Q : MM.Square) (hr : 0 < r) (hd : d.Prime)

def goalTrial (i : Bool) := pre (Border.init i) (single E₀ R B Q hr hd)

def bothGoals :=
  shared (maskSource r) (duo Model.Build.finishCode
    (goalTrial E₀ R B Q hr hd true) (goalTrial E₀ R B Q hr hd false))

mirror_code WLMI.Border.init
mirror_code WLMI.Uniform.goalTrial
mirror_code WLMI.Uniform.bothGoals

theorem both_safe (y : Input K r n) : Safe (bothGoals E₀ R B Q hr hd) y (Correct y) := by
  apply shared_safe
  intro x
  have hc (i : Bool) : Safe (goalTrial E₀ R B Q hr hd i) (y,x)
      (honest y.1 y.2.1 (objective r i y.2.2)) :=
    pre_safe (Border.init i) (single_safe E₀ R B Q hr hd)
  refine duo_safe Model.Build.finishCode (hc true) (hc false) ?_
  rintro p q ⟨⟨C,hc⟩,ha⟩ ⟨_,hb⟩
  have hu : Largest y.1 y.2.1 y.2.2 (picked p) := Dummy.largest ha
  exact ⟨finish_basis hc hu,hu,hb⟩

def bothFee (r n a v t : ℕ) :=
  let f := prepFee r n+2+4+singleFee r n a v t
  (maskSource r).cost+(f+f+(40+100*r)+50)+8

theorem both_fast (hh : d ≤ 2*l) (y : Input K r n) :
    LV.Fast (bothGoals E₀ R B Q hr hd) y
      (bothFee r n a v (Skin.Final.quota r n l (Scalar.rate Q l) t)) := by
  apply shared_fast
  intro x
  exact duo_fast _ (pre_fast (Border.init true) (single_fast E₀ R B Q hr hd hh _))
    (pre_fast (Border.init false) (single_fast E₀ R B Q hr hd hh _))

theorem both_bound (r n a v t l u : ℕ) :
    bothFee r n a v (Skin.Final.quota r n l u t) ≤
      8*Skin.Final.twoFee r n a v (Skin.Final.quota r n l u t) := by
  have he : 1000*(Dummy.size r n+1)*(r+1) ≤ Skin.Final.quota r n l u t := by
    unfold Skin.Final.quota; ring_nf; omega
  simp only [bothFee,singleFee,screenFee,verdictFee,Skin.Final.twoFee,Skin.Final.unitFee]
  omega

def multiplier (d : ℕ) := 2*((8*d)*(8*d))

variable [Fintype (byRadix (K:=K) B).Space] [Fintype (byMix (K:=K) B).Space]
  [Fintype (rollTrial (K:=K) B Q hd.pos).Space]

theorem both_success (hl : 0 < l) (hlt : l < d) (hh : d ≤ 2*l)
    (hb : 2*b ≤ 2^l) (y : Input K r n) :
    Success (bothGoals E₀ R B Q hr hd) y (multiplier d) := by
  have hm : Fintype.card (Points r) ≤ 2*mass (Hits (r:=r) K) := by
    have ha := hits_mass K hr
    have hb' := mass_compl (Hits (r:=r) K)
    omega
  apply shared_success (m:=(8*d)*(8*d)) _ hm
  intro x hx
  have hc (i : Bool) : Success (goalTrial E₀ R B Q hr hd i) (y,x) (8*d) :=
    pre_success (Border.init i)
      (single_success E₀ R B Q hr hd hl hlt hh hx hb)
  exact duo_success _ (hc true) (hc false)

end WLMI.Uniform
