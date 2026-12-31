import Rank2.Internal.HeightPanel

/-! Nonuniform numerical constants do not depend on the alphabet
length or the problem dimension. Program selection depends only on
those two dimensions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Polynomial
open Bridge (frames size frames_le size_growth)

structure Rates where
  bool : ℝ
  avoid : ℝ
  invert : ℝ
  T : ℕ
  G : ℕ
  U : ℕ
  B : ℕ[X]
  P : ℕ[X]
  posBool : 0 < bool
  posAvoid : 0 < avoid
  posInvert : 0 < invert
  posT : 0 < T
  posG : 0 < G

structure Times where
  bool : ℕ
  thin : ℕ
  avoid : ℕ
  square : ℕ
  invert : ℕ

def Rates.bill (R : Rates) (m : ℕ) (t : Times) : Fee :=
  ⟨size m,t.bool,R.B,t.thin,R.T*size m,t.avoid,R.P,
    t.square,R.G*size m,t.invert,R.U*(4*size m)⟩

structure Allowed (R : Rates) (ε : ℝ) (m : ℕ) (t : Times) : Prop where
  bool : (t.bool:ℝ) ≤ R.bool*(width m:ℝ)^(9/4+ε)
  thin : (t.thin:ℝ) ≤ R.T*(size m:ℝ)^(2+ε)
  avoid : (t.avoid:ℝ) ≤ R.avoid*(width (Radar.size m):ℝ)^(1+ε)
  square : (t.square:ℝ) ≤ R.G*(size m:ℝ)^(9/4+ε)
  invert : (t.invert:ℝ) ≤ R.invert*(size m:ℝ)^(9/4+ε)

variable {α : Type} {L m h d b : α → ℕ} {t : α → Times} {R : Rates} {ε : ℝ}

theorem allowed_costs (hε : 0 < ε) (ht : ∀ x, Allowed R ε (m x) (t x)) :
    Costs m (fun x => R.bill (m x) (t x)) ε := by
  have hl : (0:ℝ) ≤ 1+ε := by linarith
  have hp : (0:ℝ) ≤ 9/4+ε := by linarith
  have hs := size_growth m
  have hv := (radar_growth m).pre (by norm_num) 1
  exact ⟨⟨R.bool,R.posBool,fun x => (ht x).bool⟩,
    Growth.scale R.posAvoid hl hv (fun x => (ht x).avoid),
    Growth.scale (Nat.cast_pos.mpr R.posT) (by linarith) hs (fun x => (ht x).thin),
    Growth.scale (Nat.cast_pos.mpr R.posG) hp hs (fun x => (ht x).square),
    Growth.scale R.posInvert hp hs (fun x => (ht x).invert)⟩

variable (R : Rates) (t : α → Times)

theorem rate_poly (pm : Poly L m) :
    Poly L (fun x => frames (m x)) ∧ Poly L (fun x => (R.bill (m x) (t x)).N) ∧
    Poly L (fun x => (R.bill (m x) (t x)).T) ∧ Poly L (fun x => (R.bill (m x) (t x)).G) ∧
    Poly L (fun x => (R.bill (m x) (t x)).U) := by
  have pw := (Poly.const L 1).add pm
  have pn := (Poly.const L 4).mul pw
  exact ⟨pw.mono (fun _ => frames_le _),pn,(Poly.const L R.T).mul pn,
    (Poly.const L R.G).mul pn,(Poly.const L R.U).mul ((Poly.const L 4).mul pn)⟩

theorem poly_solve (pm : Poly L m) (pb : Poly L b) :
    Poly L (fun x => Board.solveH (m x) (frames (m x)) (b x) (R.bill (m x) (t x))) := by
  obtain ⟨pk,pN,pT,pG,pU⟩ := rate_poly R t pm
  have p₂ := Poly.const L 2
  have pj := Bridge.poly_state pN pG pU ((p₂.mul pb).add (Poly.const L 3))
  have pc := pb.envelope (poly_peak pb)
  have pd := pc.envelope ((poly_grow R.P pm pk pb pj pN pT).envelope
    (poly_close R.B pm pk pb pj))
  have ph := pb.envelope (p₂.envelope pd)
  have pr := ph.envelope (poly_short 5 (ph.envelope (poly_point pN pG pU ph)))
  exact pc.envelope (p₂.envelope pr)

theorem poly_total (Q : ℕ[X]) (pm : Poly L m) (ph : Poly L h) (pd : Poly L d) :
    Poly L (fun x => Cut.fullH (m x) (frames (m x)) (h x) (d x) (R.bill (m x) (t x)) Q) := by
  have pb := ph.staticMax (cap Cut.normalBox)
  have pa := poly_assemble pb
  have pc := pa.envelope (poly_solve R t pm pa)
  exact pb.envelope (pc.envelope (Poly.eval Q ((pb.add pd).add pm)))

theorem total_bits (R : Rates) (Q : ℕ[X]) :
    ∃ J : ℕ[X], ∀ m h d t,
      Cut.fullH m (frames m) h d (R.bill m t) Q ≤ J.eval (h+d+m) := by
  let L := fun x : ℕ × ℕ × ℕ × Times => x.1+x.2.1+x.2.2.1
  have ph : Poly L (fun x => x.1) := Poly.basic (fun _ => by unfold L; omega)
  have pd : Poly L (fun x => x.2.1) := Poly.basic (fun _ => by unfold L; omega)
  have pm : Poly L (fun x => x.2.2.1) := Poly.basic (fun _ => by unfold L; omega)
  obtain ⟨J,hJ⟩ := poly_total R (fun x => x.2.2.2) Q pm ph pd
  exact ⟨J,fun m h d t => hJ (h,d,m,t)⟩

end Rank2.Internal.Star
