import Rank2.Internal.Gather

/-! Testing a given small support and producing a witness from it.
Repeated slots are combined at the end, with an explicit height cost. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Surface Bundle Frag

variable {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {m k d w h c H : ℕ} {g : Gauge K} {x : A K} {s : Support m}
    {a : Left m K} {C : Mid m K} {b : Right m K}
    {F : Fetch A m} {L : Code A (Layout m)}
    {σ : Fin k → SiteAddr A m} {τ : Fin k → Fin m} {M : Surface m K}
    {p : Code A (Point d)} {z : Fin d → K} {u : Fin k → K}

namespace Read

def test (k : ℕ) : Code (Six k) Flag :=
  opposite (every fun c => opposite (accepts c))

theorem test_iff [Nonempty (Fin k)] {y : Fin 6 → K} (hy : Function.Injective y)
    (hc : Covers τ s) (t : Fin m → K) :
    val (test k) (y,subL τ a,subB τ C,subR τ b) = true ↔ ¬Vanishes a C b s t := by
  rw [test,val_opposite,val_every]
  rw [not_forall]
  refine (exists_congr fun c => ?_).trans (b := ∃ c, Witness (subL τ a) (subB τ C) (subR τ b) (y ∘ c)) ?_
  · rw [val_opposite,not_not,accepts_iff]
  · exact ⟨fun ⟨c,h⟩ => ((witness_iff τ _).mpr h).not_vanishes (hc.on _) t,fun h => hc.grid h hy (by decide)⟩

def sample (F : Fetch A m) (L : Code A (Layout m)) (σ : Fin k → SiteAddr A m)
    (p : Code A (Point d)) (hd : 6 ≤ d) : Code A (Six k) :=
  .pair (six p hd) (data F L σ)

theorem sample_ok (hf : ReadsAt g F x M w h) (hL : Cost g L x vector 0 0)
    (hs : Addresses g σ x τ) (hp : Cost g p x z 0 h) (hd : 6 ≤ d) :
    Cost g (sample F L σ p hd) x
      (z ∘ Fin.castLE hd, subL τ M.lhs, subB τ M.mid, subR τ M.rhs) (24+dataW k w) h := by
  have hh := (six_ok hp hd).pair (data_ok hf hL hs)
  rw [max_self] at hh
  exact hh

def detect (F : Fetch A m) (L : Code A (Layout m)) (σ : Fin k → SiteAddr A m)
    (p : Code A (Point d)) (hd : 6 ≤ d) : Code A Flag :=
  .seq (sample F L σ p hd) (test k)

def detectW (k w : ℕ) := 24+dataW k w+cap (test k)
def detectH (k h : ℕ) := max h (cap (test k)*(h+1))

theorem detect_ok [Nonempty (Fin k)] (hf : ReadsAt g F x M w h) (hL : Cost g L x vector 0 0)
    (hs : Addresses g σ x τ) (hp : Cost g p x z 0 h) (hd : 6 ≤ d) (hz : Function.Injective z)
    (hc : Covers τ s) (t : Fin m → K) :
    Tests g (detect F L σ p hd) x (¬Vanishes M.lhs M.mid M.rhs s t)
      (detectW k w) (detectH k h) :=
  ⟨_,(sample_ok hf hL hs hp hd).fixed (test k),test_iff (six_inj hz hd) hc t⟩

def produce (F : Fetch A m) (L : Code A (Layout m)) (σ : Fin k → SiteAddr A m)
    (p : Code A (Point d)) (hd : 6 ≤ d) : Code A (Both Flag (Point m)) :=
  .pair (.flag true) (scatter σ (.seq (sample F L σ p hd) (Frag.choose k)))

def produceW (m k w : ℕ) := 1+scatterW m k (24+dataW k w+cap (Frag.choose k))
def produceH (k h : ℕ) := scatterH k (max h (cap (Frag.choose k)*(h+1)))

theorem produce_ok [Nonempty (Fin k)] (hf : ReadsAt g F x M w h) (hL : Cost g L x vector 0 0)
    (hs : Addresses g σ x τ) (hp : Cost g p x z 0 h) (hd : 6 ≤ d) (hz : Function.Injective z)
    (hc : Covers τ s) {t : Fin m → K} (hv : ¬Vanishes M.lhs M.mid M.rhs s t) :
    Yields g (produce F L σ p hd) x (fun y => WitnessResult M.lhs M.mid M.rhs y.1 y.2)
      (produceW m k w) (produceH k h) := by
  have hw := hc.grid hv (six_inj hz hd) (by decide)
  obtain ⟨c,hc,he⟩ := choose_ok _ hw
  have hh := (sample_ok hf hL hs hp hd).fixed (Frag.choose k)
  rw [he] at hh
  have hr := (Cost.flag g x true).pair (scatter_ok hs hh)
  rw [Nat.zero_max] at hr
  exact ⟨_,hr,Or.inr ⟨rfl,(witness_iff τ _).mpr hc⟩⟩

end Read

end Rank2.Internal

