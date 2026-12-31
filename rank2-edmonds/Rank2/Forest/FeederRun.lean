import Rank2.Forest.Feeder

/-! A caller may supply a freshly computed bank at twenty operations
per entry. The bank is packed once before the normalized extension. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space.Feeder
open Code Run Polynomial Elim Stripe Meso.Delay
open scoped Classical

variable {I J T K : Type} [Fintype I] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq J] [DecidableEq T]
    {m n p b d w H G u h : ℕ} {ε D : ℝ} {P : ℕ[X]} {A : Wire}
    [Field K] [DecidableEq K] {g : Gauge K} {x : A K}
    {Y : Matrix I J K} {M : Matrix T J K} {e : I → J}
    {y : Bank A I J} {a : Bank A T J}

def load (q : Builder I J T) (e : I → J) (y : Bank A I J) (a : Bank A T J) :
    Flow A (Extended I J) :=
  .keep (.matrix a) (q.insert e (Bank.pull .fst y) (Code.get .snd))

def Ceiling (G : ℕ) (P : ℕ[X]) :=
  ∀ m H t h : ℕ, t ≤ 8*width m → h + height m H G t h ≤ P.eval (m+H+h)

theorem loaded {q : Builder I J T} (hc : Ceiling G P)
    (hq : Ready q (8*width m) (raw D ε m d w (Fintype.card T))
      (H+Fintype.card T+1) (8*width (Fintype.card T)) (G*(8*width (Fintype.card T))))
    (hy : Delivers g y x Y 4 h) (ha : Delivers g a x M 20 h)
    (hn : Reduced e Y) (hs : Source g u Y) (hm : Small g u M) :
    Arrives g (load q e y a) x (fun r V => Enlarged g u e Y M r (Matrix.of V))
      (work D ε m d w (Fintype.card T)) (P.eval (m+H+h)) := by
  have ht := hc m H _ h hq.rowsM
  have hu := area_bound (w := 20) (hq.rowsM.trans hq.fits) hq.ui
  have he := Builder.inserted e hq (hy.before (B := Mat T J) M)
    (Delivers.saved ha.small x) hn hs hm
  exact (Arrives.keep ha.pack he).weaken (by unfold work; omega)
    ((max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans ht)

def Runs (r : Flow A (Extended I J)) (e : I → J) (y : Bank A I J) (a : Bank A T J)
    (D ε : ℝ) (m b d w H : ℕ) (P : ℕ[X]) :=
  Fintype.card I ≤ 8*b → Fintype.card J ≤ 8*width m → Fintype.card T ≤ 8*b →
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (x : A K) (h u : ℕ)
      (Y : Matrix I J K) (M : Matrix T J K), Delivers g y x Y 4 h →
      Delivers g a x M 20 h → Reduced e Y → Source g u Y → Small g u M →
      Arrives g r x (fun q V => Enlarged g u e Y M q (Matrix.of V))
        (work D ε m d w (Fintype.card T)) (P.eval (m+H+h))

theorem supply (hr : Room m n p b d w H) (hc : Ceiling G P) (hv : Equipped G D ε)
    (e : I → J) (y : Bank A I J) (a : Bank A T J) :
    ∃ r : Flow A (Extended I J), Runs r e y a D ε m b d w H P := by
  by_cases ht : Fintype.card I ≤ 8*b ∧ Fintype.card J ≤ 8*width m ∧ Fintype.card T ≤ 8*b
  · obtain ⟨q,hq⟩ := hv m n p b d w H hr I J T ht.1 ht.2.1 ht.2.2
    exact ⟨load q e y a,fun _ _ _ _ _ _ _ _ _ _ _ _ => loaded hc hq⟩
  · exact ⟨.fail,fun hi hj hu => (ht ⟨hi,hj,hu⟩).elim⟩

end Rank2.Forest.Space.Feeder
