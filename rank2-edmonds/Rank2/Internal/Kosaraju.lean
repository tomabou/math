import Rank2.Internal.Back
import Rank2.Internal.Decompose

/-! Strong component labels on a directed graph with m vertices.
The work bound is quadratic even for a fully dense adjacency matrix.
Labels of representatives are idempotent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Scc

variable {m k : ℕ} {r : Fin m → ℕ} {E : Fin m → Fin m → Prop}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def backwards (o : Fin m) : ℕ → Code (Sweep m) (Region m)
  | 0 => .pair (.pair (emit _ Set.univ) (emptyMask m)) (.pair (.addr o) (identity m))
  | k+1 => .keep (backwards o k) (.keep (options o) (extend m))

theorem backwards_ok (g : Gauge K) (hr : Sequence E r) (o : Fin m)
    (k : ℕ) (hk : k ≤ m) :
    ∃ U F a f, Process E r U F a f ∧ U.ncard + k = m ∧
      Cost g (backwards o k) (bits E,r) (region U F a f) (1+9*m+k*(8+49*m)) 0 := by
  induction k with
  | zero =>
    have h₁ := emit_ok g (D := Sweep m) (bits E,r) (Set.univ : Set (Fin m))
    have h₂ := empty_ok g (D := Sweep m) (bits E,r) m
    have h₃ := Cost.addr g (A := Sweep m) (bits E,r) o
    have h₄ := identity_ok g (D := Sweep m) (bits E,r) m
    rw [backwards]
    exact ⟨_,_,_,_,Process.start E r o,by simp,((h₁.pair h₂).pair (h₃.pair h₄)).weaken
      (by omega) le_rfl⟩
  | succ k ih =>
    obtain ⟨U,F,a,f,h,hs,hc⟩ := ih (by omega)
    have hn := (Set.ncard_pos ..).mp (show 0 < U.ncard by omega)
    obtain ⟨b,x,d,y,hx,hy,ht⟩ := options_ok g E r o a U F f
    obtain ⟨U',F',a',f',h',hs',hc'⟩ := extend_ok g h hr hn hx hy
    rw [backwards,Nat.succ_mul k]
    exact ⟨U',F',a',f',h',by omega,(hc.keep (ht.keep hc')).weaken (by omega) le_rfl⟩

def labeler (o : Fin m) : Code (Edges m) (Track m) :=
  .keep (clock o) (.seq (backwards o m) (.seq .snd .snd))

def work (m : ℕ) := clockW m + (1+9*m+m*(8+49*m))

theorem labeler_ok (g : Gauge K) (E : Fin m → Fin m → Prop) (o : Fin m) :
    ∃ f, Labels E f ∧ Cost g (labeler o) (bits E) f (work m) 0 := by
  obtain ⟨r,hr,hc⟩ := clock_ok g E o
  obtain ⟨U,F,a,f,h,hs,hb⟩ := backwards_ok g hr o m le_rfl
  have he := (Set.ncard_eq_zero ..).mp (show U.ncard = 0 by omega)
  subst U
  have ht := (Peek.snd (A := Both (Mask m) (Mask m)) (B := Both (AddrV m) (Track m))
    g (included ∅,included F) (a,f)).right.cost (low_track g f)
  exact ⟨f,h.labels hr,(hc.keep (hb.seq ht)).weaken (by unfold work; omega) le_rfl⟩

end Rank2.Internal.Cut.Scc

