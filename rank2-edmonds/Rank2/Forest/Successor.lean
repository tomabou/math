import Rank2.Forest.Halt

/-! Propagate the numerical and height certificates across one
strict decrease, simultaneously adding the amortized work. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Loop
open Internal Space Meso Meso.Delay Code Run Circuit
open scoped Classical

variable {m n p c u h d w b i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x : Fin m → K}
    {f : Rates} {j : Design m n p} {s : Lane m p} {l : Spool s n K}
    {t : Scene m p} {T : Assets f d m p}
    {e : Departure s} {o : Visit s.Y} {y : Fin m → K}
    {Y Z : Memory m p} {r : Option (Memory m p)}


abbrev Tail (d n m p : ℕ) :=
  ∀ t : Scene m p, Flow (Scene.wire d n t) (End (m := m) (p := p) n)

def peak (f : Rates) (j : Design m n p) (d c u h : ℕ) :=
  max (max (Start.peak m (f.tableH j h) u c) (Outcome.peak f j c u d h))
    (max (Link.updateH f j c h) (f.fullH j h))

def Certified (b : ℕ) (j : Design m n p) (f : Rates) (g : Gauge K) (c u h : ℕ)
    (z : Fin d → K) (N : ℕ) (next : Tail d n m p) :=
  ∀ {t : Scene m p} {a : Scene.wire d n t K} {x : Fin m → K}
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K},
    t.Y.potential < N → Roof g u h x L C R →
    Scene.Ready f j g c u h z x L C R t a →
    Flows g (next t) a (Goal b j g c u t x L C R) (peak f j d c u h)

variable {M : Crossing e d n K} {A : Wire} {a : A K} {k : Link A e d n}
    {N : ℕ} {next : Tail d n m p}

theorem earlier {u' v' : ℕ} {a : End n r K}
    (hp : Costs b j T) (hc : M.Correct f j g c u h)
    (ho : Outcome.Positive j g c M.x M.C M.R M.v M.earlier o e M.y)
    (ht : Scene.Paid j e t) (hw : w ≤ Outcome.continued f j o e)
    (hu : u' ≤ Dues.whole T j e t)
    (ha : Goal b j g c u t M.y M.left M.mid M.right r a v') :
    Goal b j g c u (.run s) M.x M.L M.C M.R r a (w+(u'+v')) := by
  have hh := (Nat.add_le_add hw hu).trans (hp.step hc.start.fits ho ht)
  have hq := credit_step ht hh ha.2 ha.1.decreases
  exact ⟨ha.1.earlier hc.motion.quiet hc.valid.fresh ht.active ht.decreases,by
    rw [←Nat.add_assoc];exact hq⟩

def proceed (k : Link A e d n) (T : Assets f d m p) (j : Design m n p)
    (hb : s.delay ≤ j.block) (next : Tail d n m p) :
    Flow A (End (m := m) (p := p) n) :=
  (Link.update k T j hb).bind next

theorem proceeded (hp : Costs b j T) (hc : M.Correct f j g c u h)
    (hk : k.Reads g a M) (hr : Roof g u h M.x M.L M.C M.R)
    (ho : Outcome.Positive j g c M.x M.C M.R M.v M.earlier o e M.y)
    (hw : w ≤ Outcome.continued f j o e) (hb : s.delay ≤ j.block)
    (hn : s.Y.potential ≤ N) (hs : Certified b j f g c u h M.z N next) :
    Flows g (proceed k T j hb next) a
      (fun r z l => Goal b j g c u (.run s) M.x M.L M.C M.R r z (w+l))
      (peak f j d c u h) := by
  have hi : Link.updateH f j c h ≤ peak f j d c u h :=
    le_trans (le_max_left ..) (le_max_right ..)
  refine Flows.bind_same ((Link.updated T hb hk hc).weaken hi) ?_
  rintro t x u' ⟨ht,hu⟩
  have hN := (descends ht.paid ho).trans_le hn
  have he := hs hN (hr.move hc.motion.quiet) ht.ready
  exact he.change fun _ _ _ hy => earlier hp hc ho ht.paid hw hu hy

end Rank2.Forest.Epoch.Loop

