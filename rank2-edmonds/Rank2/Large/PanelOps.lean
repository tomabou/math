import Rank2.Large.PinCode

/-! Three bounded panel operations. The new constraint generators
are normalized using the annihilator projection, so the *output*
height depends only on the short rows guaranteed by a passed test. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Scheme
open Matrix Submodule Finset Module Elim Code Run Flow
variable {E I K : Type} [Field K] [DecidableEq K] [Fintype E] [Online.Address E] [Fintype I] [Online.Address I]
    [DecidableEq E] [DecidableEq I] {g : Gauge K}
    {n H G w b j c : ℕ} {m : Scheme n w H G} {W : Wire} {x : W K}
    {P : Matrix E E K} {A : Matrix E I K} {J : Finset E}
    {V : Submodule K (E → K)} {p : Code W (Mat E E)} {a : Code W (Mat E I)}

def freshBound (N b : ℕ) := 2 + chartBound N b + 3

def normalized (m : Scheme n w H G) (a : Code W (Mat E I)) :=
  Scheme.minus (ident E) (m.times (m.pinv (a.seq .tr)) (a.seq .tr))

omit [DecidableEq I] in
theorem normalized_ok (ha : m.Done g b x a A j)
    (he : Fintype.card E ≤ n) (hi : Fintype.card I ≤ n) (hs : Generated g c (ann A)) :
    ∃ X, m.Done g b x (m.normalized a) X (2*j+6) ∧
      X.mulVecLin.range = ann A ∧ Small g (freshBound n c) X := by
  have ht := ha.tr he hi
  obtain ⟨r,Q,hq,hQ⟩ := ht.pivot hi he
  have hv := (ident_ok m g b x he).sub (hq.mul ht he hi he) he he
  have hp : Chart (Q*Aᵀ) (pinSet Q)ᶜ (ann A) := pin_kernel hQ
  exact ⟨_,hv.atMost (by omega),hp.complement,(small_identity g E).sub (hp.small hs he)⟩

def calibrate (m : Scheme n w H G) (D : Finset E) (p : Code W (Mat E E)) :
    Flow W (Mat E E) (Finset E) :=
  let a := Scheme.minus (ident E) p
  let q := m.pinv (a.seq (masking D))
  (Flow.runOn nonzeroCols q).bind fun J =>
    .exec (Scheme.minus (ident E) (m.times a q)) J

theorem calibrate_ok (hp : m.Done g b x p P 0)
    (he : Fintype.card E ≤ n) (hc : Chart P J V)
    {D : Finset E} (hd : Seen D V) :
    ∃ Q F, F ⊆ D ∧ Chart Q F V ∧ Small g (roof n H G b 9) Q ∧
      Flow.Holds (m.calibrate D p) (height g) x Q F (14*w) (roof n H G b 9) := by
  have ha := (ident_ok m g b x he).sub hp he he
  obtain ⟨r,Z,hz,hZ⟩ := (ha.mask D he he).pivot he he
  obtain ⟨hF,hQ⟩ := hc.replace hd hZ
  have hv := (ident_ok m g b x he).sub (ha.mul hz he he he) he he
  have ht := (m.nonzeroCols_ok g Z he he).runOn hz.expr.1
  refine ⟨_,_,hF,hQ,hv.expr.2,Holds.weaken (Holds.bind ht (exec_spec hv.expr.1 _)) ?_ ?_⟩
  · omega
  · exact max_le (max_le (roof_mono _ _ _ _ (by decide)) (Nat.zero_le _)) le_rfl

def renew (m : Scheme n w H G) (p : Code W (Mat E E)) (a : Code W (Mat E I)) :
    Flow W (Mat E E) (Finset I) :=
  let v := m.times p a
  let q := m.pinv v
  (Flow.runOn nonzeroRows q).bind fun D =>
    .exec (m.times (Scheme.minus (ident E) (m.times v q)) p) D

structure Expanded (P' : Matrix E E K) (D : Finset I) (V : Submodule K (E → K))
    (A : Matrix E I K) : Prop where
  full : V ⊔ space A D = V ⊔ A.mulVecLin.range
  chart : ∃ J, Chart P' J (V ⊔ A.mulVecLin.range)
  count : finrank K V + D.card = finrank K (V ⊔ A.mulVecLin.range : Submodule K (E → K))

theorem renew_ok (hp : m.Done g b x p P 0) (ha : m.Done g b x a A 0)
    (he : Fintype.card E ≤ n) (hi : Fintype.card I ≤ n) (hc : Chart P J V) :
    ∃ P' D, Expanded P' D V A ∧ Small g (roof n H G b 7) P' ∧
      Flow.Holds (m.renew p a) (height g) x P' D (10*w) (roof n H G b 7) := by
  have hv := hp.mul ha he he hi
  obtain ⟨r,Q,hq,hQ⟩ := hv.pivot he hi
  have hs := ((ident_ok m g b x he).sub (hv.mul hq he hi he) he he).mul hp he he he
  have ht := (m.nonzeroRows_ok g Q hi he).runOn hq.expr.1
  refine ⟨_,_,⟨hc.chosen hQ,⟨_,hc.progress hQ⟩,?_⟩,hs.expr.2,
    Holds.weaken (Holds.bind ht (exec_spec hs.expr.1 _)) ?_ ?_⟩
  · rw [pinSet_card hQ,hc.width_gain,hQ.rank]
  · omega
  · exact max_le (max_le (roof_mono _ _ _ _ (by decide)) (Nat.zero_le _)) le_rfl

end Rank2.Large.Scheme
