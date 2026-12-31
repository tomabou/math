import Rank2.Large.Enroll

/-! The chart and all residual dictionaries at one level.
Only the chart and the tapes are field data. Pivot masks are
recorded when their addresses are found by explicit searches. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Bank
open Matrix Finset Code Run Module Cache Residual Scheme

variable {m a b n w H D s N t c : ℕ} {B I U K : Type}
  [Field K] [DecidableEq K] [Fintype B] [Online.Address B] [Fintype I] [Online.Address I] [Fintype U] [Online.Address U]
  [DecidableEq B] [DecidableEq I] [DecidableEq U]
  {g : Gauge K} {p q : Zones (Fin m)} {G : Finset (Fin m)}
  {A : Matrix (Line m) I K} {V : Submodule K (Line m → K)} {P : Matrix (Line m) (Line m) K}
  {J : B → Finset (Line m)} {X : Matrix (Line G.card) U K}
  {T : B → Cache.Data (Line m) I K s} {S S' : B → Finset I}
  {r : MM.Product (Line m) I (Fin s)} {δ : Line m → I}

abbrev Layer (B I : Type) (m s : ℕ) :=
  Both (Sheet B (Line m) I s) (Mat (Line m) (Line m))

structure Sound (g : Gauge K) (N b : ℕ) (A : Matrix (Line m) I K)
    (p : Zones (Fin m)) (V : Submodule K (Line m → K)) (S : B → Finset I)
    (J : B → Finset (Line m)) (T : B → Cache.Data (Line m) I K s)
    (P : Matrix (Line m) (Line m) K) : Prop where
  ready : Ready g N b A V S J T
  chart : ∃ F, Chart P F V
  divide : Divided p V
  short : Generated g b V

omit [DecidableEq B] [DecidableEq I] [DecidableEq K] [Fintype B] [Online.Address B] [Fintype I] [Online.Address I] in
theorem Sound.later (h : Sound g N b A p V S J T P) (hq : p.Later q) :
    Sound g N b A q V S J T P :=
  ⟨h.ready,h.chart,h.divide.later hq,h.short⟩

def send (e : Scheme n w H D) (r : MM.Product (Line m) I (Fin s)) (δ : Line m → I)
    (G : Finset (Fin m)) (U : Type) [Fintype U] [Online.Address U] [DecidableEq U]
    (J : B → Finset (Line m)) :
    Flow (Both (Layer B I m s) (Mat (Line G.card) U)) (Layer B I m s) (B → Finset (Line m)) :=
  let first := ((e.enroll G U).right (Sheet B (Line m) I s)).pre
    (.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd))
  first.bind fun F =>
    (install r δ (liftedView F.1 U) F.2 J).withData
      (.pair .fst (.seq .snd .snd)) fun _ =>
      .pair (.seq .snd .fst) (.seq (.seq .fst .snd) .fst)

def sendH (N n H D c b : ℕ) :=
  max (roof n H D (chartBound N b+b) 7) (arriveH N c b)

omit [DecidableEq I] [Online.Address I] in
theorem send_ok (e : Scheme n w H D) (hl : Limits r g A N b t c)
    (h : Sound g N b A p V S J T P) (hδ : ∀ i, A.col (δ i) = (1 : Matrix (Line m) (Line m) K).col i)
    (hg : p.Valid a) (i : Fin m) (he : G = p.group i)
    (hs : Small g b X) (ha : a*2 ≤ N) (ha' : a*2 ≤ n) (hu : Fintype.card U ≤ n)
    (hb : 2 ≤ b) :
    ∃ J' T' P', (∀ k, J k ⊆ J' k) ∧
      Sound g N b A p (V ⊔ pushSpace G X) S J' T' P' ∧
      Flow.Holds (send e r δ G U J) (height g) ((sheet T,P),X) (sheet T',P') J'
        (12*w + Fintype.card B*4 + fee N s t (a*2) 4 (finrank K V)
          (finrank K (V ⊔ pushSpace G X : Submodule K (Line m → K))) S S J J')
        (sendH N n H D c b) := by
  subst G
  obtain ⟨F,hF⟩ := h.chart
  obtain ⟨P',Y,hY,hw⟩ := e.enroll_ok hF h.divide (hg.closed i)
    ((hF.small h.short hl.rows).mono (Nat.le_add_right _ _))
    (hs.mono (Nat.le_add_left _ _)) (line_bound hg ha' i) hu
  have hd := liftedView_ok hs (hg.size i)
  obtain ⟨J',T',hj,ht,hr⟩ := install_ok hl h.ready hδ hd ha hb hY.full hY.count
  have h₁ : Meets ((Code.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd) :
      Code (Both (Layer B I m s) (Mat (Line (p.group i).card) U))
        (Both (Sheet B (Line m) I s) (Window (p.group i) U))).run (height g) ((sheet T,P),X))
      (sheet T,P,X) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.pair .fst (.seq .snd .snd) :
      Code (Both (Sheet B (Line m) I s) (Window (p.group i) U))
        (Both (Sheet B (Line m) I s) (Mat (Line (p.group i).card) U))).run (height g)
          (sheet T,P',X)) (sheet T,X) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ := hr.withData (g := fun _ => .pair (.seq .snd .fst) (.seq (.seq .fst .snd) .fst))
    h₂ (k := 0) (c := 0) (z := (sheet T',P')) ⟨rfl,le_rfl,le_rfl⟩
  have hv := Flow.Holds.bind ((hw.right (C := Sheet B (Line m) I s) (sheet T)).pre h₁)
    (f := fun Y : CompactIndex.Book (p.group i) × Finset U =>
      (install r δ (liftedView Y.1 U) Y.2 J).withData
      (.pair .fst (.seq .snd .snd)) fun _ =>
      .pair (.seq .snd .fst) (.seq (.seq .fst .snd) .fst)) h₃
  have hdv := h.divide.add (Divided.single hg i X.mulVecLin.range)
  rw [← LinearMap.range_comp,← Matrix.mulVecLin_mul] at hdv
  rw [pushSpace,← LinearMap.range_comp,← Matrix.mulVecLin_mul]
  unfold send
  exact ⟨J',T',P',hj,⟨ht,hY.chart,hdv,h.short.both (Generated.axis hb hs)⟩,
    hv.weaken (by omega) (by unfold sendH; omega)⟩

end Rank2.Large.Bank
