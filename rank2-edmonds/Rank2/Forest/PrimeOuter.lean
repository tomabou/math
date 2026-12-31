import Rank2.Forest.OuterScale

/-! From reduced, unbalanced charts to the entire no-center prime
solver. Normalization and changes of frame preserve every restriction
used by a returned witness. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Internal Frag Scan
open Internal.Cut (SelectV PrimeReply)
open Internal.Star (TableW)
variable {m d h : ℕ} {K : Type} [Field K] {W : Cells m K}
    {i j k l o : Fin m} {p q : Fin m → Fin m} {r : Fin m → K} {c : K}
    {half : Bool} {g : Gauge K} {z : Fin d → K} {T : Tariff m} {E : Supply d m}


variable {need : Bool} {n : ℕ} {k₀ : TestTree d m}
    {a : Left m K} {C : Mid m K} {b : Right m K}

def ActionSpec (need : Bool) (n : ℕ) (E : Supply d m) (k₀ : TestTree d m) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (W : Cells m K) (p q σ τ : Fin m → Fin m) (μ : Fin m → ℕ) (T : Tariff m),
    Available E T need → Ready g h z W → Standard W → Naji.Prime (Edge W) → Reduced W p q →
    Scan.Order W E.o σ τ μ → ¬Balanced W →
      Executes T g h n k₀ (((z,W),p,q),σ,τ) (Check W (slots need) (Sound W))

def ActiveCase (need : Bool) (n : ℕ) :=
  ∀ d m : ℕ, ∀ E : Supply d m, ∃ k₀ : TestTree d m, ActionSpec need n E k₀

namespace Outer
open Atomic
variable [DecidableEq K]

omit [DecidableEq K] in
theorem undo {y : PrimeReply m K}
    (hv : Check (reduced W p q) n (Sound (reduced W p q)) y) :
    Check W n (Sound W) y := by
  rcases hv with ⟨h,hh⟩|⟨h,hs⟩
  · exact .inl ⟨h,fun s hm ht => hh s (hm.changed ..) ht⟩
  exact .inr ⟨h,Sound.back hs⟩

def canonical (E : Supply d m) (k₀ : TestTree d m) : Scan.Task d m :=
  .keep (refs E.o) (.seq (transform d m) (.keep (Scan.order d E.o) k₀))

theorem canonical_ok (hk : ActionSpec need n E k₀)
    (ha : Available E T need) (hr : Ready g h z W) (hw : Standard W)
    (hg : Naji.Prime (Edge W)) (hn : Cut.NoCenter W) (hb : ¬Balanced W) :
    Executes T g h (1+(1+(1+n))) (canonical E k₀) (z,W) (Check W (slots need) (Sound W)) := by
  apply (refs_ok T hr hg E.o).keep
  rintro ⟨p,q⟩ hp _
  let V := reduced W p q
  have hv : Standard V := hw.changed ..
  have h' : ¬Balanced V := by
    unfold V reduced Balanced
    rw [hw.turn_gap]
    exact hb
  have ht := transform_ok (T := T) (hr.raised T 1) p q
  apply (ht.gives (show ((z,V),p,q) = ((z,V),p,q) from rfl)).seq
  intro y hy hl
  subst y
  have he : Ready g (T.horizon 1 (T.horizon 1 h)) z V :=
    ⟨((hr.raised T 1).raised T 1).tiny,⟨hr.alphabet.1,hl.1.1⟩,hl.1.2⟩
  apply (order_ok (T := T) he (show Naji.Prime (Edge V) from hg) p q E.o).keep
  rintro ⟨σ,τ⟩ ⟨μ,ho⟩ _
  apply (hk K g _ z V p q σ τ μ T ha (he.raised T 1) hv hg
    ((hp.all hw hn).reduced hw) ho h').imp
  exact fun _ hh => undo hh

def unbalanced (t : Fin m × Fin m) : Code (WeightInput d m) Flag :=
  opposite (.isZero (getGap .snd (.addr t.1) (.addr t.2)))

theorem unbalanced_ok (hr : Ready g h z W) (t : Fin m × Fin m) :
    Tests g (unbalanced t) (z,W) (gap W t.1 t.2 ≠ 0) 512 (roof 512 h) := by
  apply Atomic.test hr.input
  · simp only [unbalanced,opposite,getGap,getP,getR,box,Code.get,Code.atIdx,Code.sub,cap]
    decide
  rw [unbalanced,val_opposite,val_isZero,decide_eq_true_eq]; rfl

def split (need : Bool) (E : Supply d m) (k₀ : TestTree d m) : Scan.Task d m :=
  Frag.seek unbalanced (fun _ => canonical E k₀) (balanced need E)

theorem split_ok (hk : ActionSpec need n E k₀) (ha : Available E T need)
    (hr : Ready g h z W) (hw : Standard W) (hg : Naji.Prime (Edge W)) (hn : Cut.NoCenter W) :
    Executes T g h (1+(1003+n)) (split need E k₀) (z,W) (Check W (slots need) (Sound W)) := by
  apply Executes.find (n := 1003+n) (P := fun t => gap W t.1 t.2 ≠ 0)
    (unbalanced_ok hr) (by decide) (count_two m)
  · intro t ht
    exact (canonical_ok hk ha hr hw hg hn (fun h => ht (h _ _))).mono (by omega)
  intro hm
  exact (balanced_ok ha hr hw hg hn (fun i j => not_not.mp (hm (i,j)))).mono (by omega)

omit [DecidableEq K] in
theorem conclude (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    {y : PrimeReply m K}
    (h : Check (clean (Rect.normal a C b)) (slots need)
      (Sound (clean (Rect.normal a C b))) y) : Cut.PrimeAnswer need a C b y := by
  rcases h with hr|⟨hf,hs⟩
  · refine .inr ⟨hr.1,fun hv => hr.global (mute hl ha hv),?_⟩
    rintro rfl hv
    exact hr.local (by decide) (mute hl ha hv)
  exact .inl ⟨hf,hs.conclude hl ha⟩

def enter (need : Bool) (E : Supply d m) (k₀ : TestTree d m) : Cut.PrimeSolver d m :=
  .seq (init d m) (split need E k₀)

theorem enter_ok (hk : ActionSpec need n E k₀) (ha : Available E T need)
    (hi : Cut.Admissible g h z a C b) (hg : Naji.Prime (Cut.system hi.pairwise hi.active).edge)
    (hn : Cut.NoCenter (Rect.normal a C b)) :
    Executes T g h (1+(1+(1003+n))) (enter need E k₀) (Cut.normalized z a C b)
      (Cut.PrimeAnswer need a C b) := by
  let W := clean (Rect.normal a C b)
  have ht := init_ok (T := T) hi
  apply (ht.gives (show (z,W) = (z,W) from rfl)).seq
  intro y hy hl
  subst y
  have hr : Ready g (T.horizon 1 h) z W :=
    ⟨hi.bound.trans (T.wide ..),⟨hi.symbols,hl.1⟩,hl.2⟩
  have he : Edge W = (Cut.system hi.pairwise hi.active).edge := by
    funext i j
    rw [Edge,H,show W = clean (Rect.normal a C b) from rfl,clean_H]
    rfl
  have hn' : Cut.NoCenter W := fun k hk => hn k (fun i hi => by
    have hu := hk i hi
    rw [show W = clean (Rect.normal a C b) from rfl,clean_H] at hu
    exact hu)
  have hw : Standard W := standard (hi.pairwise.framed hi.active) hi.pairwise
  exact (split_ok hk ha hr hw (by rw [he]; exact hg) hn').imp
    (fun _ hh => conclude hi.pairwise hi.active hh)

theorem fixed (ha : ActiveCase need n) : Provision.Fixed need (1+(1+(1003+n))) := by
  intro d m E T ht
  obtain ⟨k₀,hk⟩ := ha d m E
  exact ⟨enter need E k₀,fun _ _ _ _ _ _ _ _ _ hi hg hn => enter_ok hk ht hi hg hn⟩

end Outer

theorem via_active {ε : ℝ} (hε : 0 < ε) (ha : ActiveCase need n) :
    Cut.PrimeSpeed need (Star.exponent need ε) :=
  Provision.speed hε (Outer.fixed ha)

end Rank2.Prime

