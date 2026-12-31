import Rank2.Forest.TwoSites

/-! A complete extraction of the two persistent coefficients from a
nonzero projected entry. No extra table search is required after the
path has been located. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.PairScan
open Internal Circuit

variable {m : ℕ} {J K H U V : Type} [Field K]
    {D S : Support m} {T : Tree S} {u v : Fin m}
    {a : Left m K} {b : Right m K} {C : Mid m K} {R : Matrix (Line m) J K}
    {P : Palette m U V K} {ρ : Option J → U} {r : Fin m → Duo.KeyVec m U V}
    {M : Memo J D S}

structure Saved (a : Left m K) (C : Mid m K) (b : Right m K) (R : Matrix (Line m) J K)
    (M : Memo J D S) : Prop where
  full : Failed a C b R M.full
  part : Failed (a*mask S K) C b R M.part

theorem Failed.retained {q : Mark J u v}
    (hρ : ∀ c, Forest.extend b (actual R) c = Duo.probe P (ρ c))
    (ho : Observes P r a) (h : Failed a P.C b R q) :
    (q.test ρ r).value P.read ≠ 0 := by
  rw [Mark.test,Test.value_single,localExpr_value _ (ho _) (ho _),← hρ]
  exact (failure_iff q).mp h

theorem Saved.retained (hρ : ∀ c, Forest.extend b (actual R) c = Duo.probe P (ρ c))
    (ho : Observes P r a) (h : Saved a P.C b R M) :
    Clear P.read (M.guards ρ r) :=
  clear_cons.mpr ⟨h.full.retained hρ ho,clear_cons.mpr
    ⟨h.part.retained hρ (ho.masked _),clear_nil⟩⟩

variable {A B : Wire} [DecidableEq K] {g : Gauge K} {x : A K} {w h n t s : ℕ}
    {z : Sample A m (Option J)} {Q : B K → Prop} {G : Guide m J}
    {k : Memo J D S → Code A B}

def masked (z : Sample A m (Option J)) (S : Support m) : Sample A m (Option J) :=
  { z with a := fun i p => if S p.1 then z.a i p else .lit false }

theorem masked_ready (S : Support m)
    (hz : z.Ready g x a C (augmented R b) w h) (hw : 1 ≤ w) (hh : 2 ≤ h) :
    (masked z S).Ready g x (a*mask S K) C (augmented R b) w h := by
  refine ⟨?_,hz.core,hz.input⟩
  intro i p
  simp only [masked,mul_mask]
  split
  · exact hz.row i p
  · exact (Gives.zero g x).weaken hw hh

def remember (D S : Support m) (z : Sample A m (Option J)) (G : Guide m J)
    (k : Memo J D S → Code A B) (fallback : Code A B) :=
  if e : S G.i = true ∧ D G.i = true ∧ D G.j = true then
    scan z G.probes G.i G.j (fun f =>
      scan (masked z S) G.probes G.i G.j
        (fun p => k ⟨G.i,G.j,e.1,e.2.1,e.2.2,f,p⟩) fallback) fallback
  else fallback

theorem remember_runs (fallback : Code A B) (hd : Double D S a C b R G)
    (hz : z.Ready g x a C (augmented R b) w h) (hw : 1 ≤ w) (hh : 2 ≤ h)
    (hk : ∀ M, Saved a C b R M → Runs g (k M) x Q t s) :
    Runs g (remember D S z G k fallback) x Q (2*work w+t) (max (Sample.peak h) s) := by
  have he : S G.i = true ∧ D G.i = true ∧ D G.j = true := ⟨hd.first,hd.left,hd.right⟩
  rw [remember,dite_eq_left he]
  refine (scan_runs (t := work w+t) (s := max (Sample.peak h) s) fallback hz hd.raw
    (k := fun f => scan (masked z S) G.probes G.i G.j
        (fun p => k ⟨G.i,G.j,he.1,he.2.1,he.2.2,f,p⟩) fallback) ?_).weaken
          (by omega) (by omega)
  intro f hf
  exact scan_runs fallback (masked_ready S hz hw hh) hd.masked (fun p hp =>
    hk ⟨G.i,G.j,he.1,he.2.1,he.2.2,f,p⟩ ⟨hf,hp⟩)

variable {q : Bank A Unit (Line m)} {L : Lead m J}

def capture (D : Support m) (T : Tree S) (z : Sample A m (Option J))
    (q : Bank A Unit (Line m)) (n : ℕ) (L : Lead m J)
    (k : Memo J D S → Code A B) (fallback : Code A B) :=
  Lead.start T z.a q n L (fun G => remember D S z G k fallback)

def captureW (n w : ℕ) := Lead.work n w + 2*work w

theorem capture_runs (fallback : Code A B)
    (hm : L.Valid D T a C b R) (hd : Inside S D) (hl : Live S b) (ho : T.Oriented C b)
    (hz : z.Ready g x a C (augmented R b) w h) (hq : Delivers g q x (T.predicted C b) w h)
    (hw : 1 ≤ w) (hh : 2 ≤ h) (hn : m ≤ 2^n)
    (hk : ∀ M, Saved a C b R M → Runs g (k M) x Q t s) :
    Runs g (capture D T z q n L k fallback) x Q
      (captureW n w+t) (max (Sample.peak h) s) := by
  exact (Lead.start_runs (k := fun G => remember D S z G k fallback) hm hd hl ho
    hz.row hq hn (fun _ he => remember_runs fallback he hz hw hh hk)).weaken
      (by unfold captureW; omega) (by unfold Sample.peak; omega)

end Rank2.Forest.PairScan
