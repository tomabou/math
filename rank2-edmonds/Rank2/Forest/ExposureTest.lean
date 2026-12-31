import Rank2.Forest.ExposureProbe

/-! Exact vanishing checks on a window. Every failure
allows a witness using just six alphabet coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play
open Pencil Transfer
open scoped Classical

variable {m d k i j n w h c b' U : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Left m K} {C R : Mid m K} {b : Right m K} {x y r t : Fin m}
  {g : Gauge K} {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
  {G : Roads m} {S : Schedule m} {σ : Fin 6 → Fin m} {M : Surface m K}

open Frag

def readFace : Code (Internal.Face 6) (Instance 6) :=
  .pair (.matrix (fun _ i => .get .arg none (some i)))
    (.pair (.matrix (fun i j => .get .arg (some i) (some j)))
      (.matrix (fun i _ => .get .arg (some i) none)))

def sample (k : ℕ) (σ : Fin 6 → Fin m) (hd : 6 ≤ d) : Code (Desk d m k) (Frag.Six 6) :=
  .pair (Read.six .fst hd) ((subF d k σ).seq readFace)

def sampled (z : Fin d → K) (M : Surface m K) (σ : Fin 6 → Fin m) (hd : 6 ≤ d) :
    Frag.Six 6 K :=
  let N := window M σ
  (z ∘ Fin.castLE hd,N.lhs,N.mid,N.rhs)

def sampleW (k : ℕ) := 24+(subW k+cap readFace)
def sampleH (k h : ℕ) := max h (max (subH k h) (cap readFace*(subH k h+1)))

theorem sample_ok (e : Data g h z u D) (σ : Fin 6 → Fin m) (hd : 6 ≤ d) :
    Cost g (sample k σ hd) (entry z u D) (sampled z D.flat σ hd)
      (sampleW k) (sampleH k h) :=
  (Read.six_ok e.fst hd).pair ((sub_ok e σ).fixed readFace)

def alarm (k : ℕ) (σ : Fin 6 → Fin m) (hd : 6 ≤ d) : Code (Desk d m k) Flag :=
  (sample k σ hd).seq (Read.test 6)

def alarmW (k : ℕ) := sampleW k + cap (Read.test 6)
def alarmH (k h : ℕ) := max (sampleH k h) (cap (Read.test 6)*(sampleH k h+1))

omit [DecidableEq K] in
theorem shortGrid (e : Function.Injective z) (hd : 6 ≤ d) (h : ¬ Tiny (window M σ)) :
    ∃ v : Fin 6 → Fin 6, Witness (window M σ).lhs (window M σ).mid (window M σ).rhs
      ((z ∘ Fin.castLE hd) ∘ v) := by
  obtain ⟨v,hv⟩ := witness_grid h (Read.six_inj e hd) (by decide)
  exact ⟨v,by simpa only [Bridge.delta_zero] using hv⟩

theorem alarm_ok (e : Data g h z u D) (σ : Fin 6 → Fin m) (hd : 6 ≤ d) :
    Tests g (alarm k σ hd) (entry z u D) (¬Tiny (window D.flat σ)) (alarmW k) (alarmH k h) := by
  refine ⟨_,(sample_ok e σ hd).fixed (Read.test 6),?_⟩
  let N := window D.flat σ
  let y := z ∘ Fin.castLE hd
  change val (Read.test 6) (y,N.lhs,N.mid,N.rhs) = true ↔ _
  rw [Read.test,val_opposite,val_every,not_forall]
  refine (exists_congr fun v => ?_).trans (b := ∃ v : Fin 6 → Fin 6,
    Witness N.lhs N.mid N.rhs (y ∘ v)) ?_
  · erw [val_opposite,not_not,accepts_iff]
  exact ⟨fun ⟨_,h⟩ => h.not_vanishes (Plain.global _) 0,
    shortGrid e.symbols.1 hd⟩

def direct (σ : Fin 6 → Fin m) : Fin 6 → SiteAddr (Desk d m k) m :=
  fun i => .addr (σ i)

def witnessF (k : ℕ) (σ : Fin 6 → Fin m) (hd : 6 ≤ d) : Code (Desk d m k) (Point m) :=
  Read.scatter (direct σ) ((sample k σ hd).seq (Frag.choose 6))

def witnessW (m k : ℕ) := Read.scatterW m 6 (sampleW k + cap (Frag.choose 6))
def witnessH (k h : ℕ) := Read.scatterH 6 (max (sampleH k h)
  (cap (Frag.choose 6)*(sampleH k h+1)))

theorem witness_ok (e : Data g h z u D) (hσ : ¬Tiny (window D.flat σ)) (hd : 6 ≤ d) :
    Yields g (witnessF k σ hd) (entry z u D) (Witness D.flat.lhs D.flat.mid D.flat.rhs)
      (witnessW m k) (witnessH k h) := by
  have hw := shortGrid e.symbols.1 hd hσ
  obtain ⟨v,hv,hc⟩ := choose_ok _ hw
  have hh := (sample_ok e σ hd).fixed (Frag.choose 6)
  change val (Frag.choose 6) (sampled z D.flat σ hd) = _ at hc
  rw [hc] at hh
  have ha : Addresses g (direct σ) (entry z u D) σ :=
    fun i => (Cost.addr _ _ _).weaken (by decide) le_rfl
  exact ⟨_,Read.scatter_ok ha hh,(Bundle.witness_iff σ _).mpr hv⟩

end Rank2.Expose.Device

