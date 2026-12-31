import Rank2.Forest.Successor

/-! Finalize a gain, read the current dense tables on a terminal
miss, or pass to the successor chart. -/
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


variable {A : Wire} {a : A K} {k : Registers A s d n}
    {N : ℕ} {next : Tail d n m p}

def readOut (k : Registers A s d n) (f : Rates) (j : Design m n p)
    (hb : s.delay ≤ j.block) : Code A (Closing m n p) :=
  .pair (.seq k.held (f.full j (Nat.zero_le m) hb)) (.pair k.point k.probe)

theorem readOut_ok (hr : k.Reads g a z x L C R v l)
    (hc : Sitting f j s g c u h z x L C R v l) (hb : s.delay ≤ j.block) :
    Meets ((readOut k f j hb).run (height g) a)
      ((L,C,R),x,v) (f.fullW j 0) (f.fullH j h) := by
  have hs := hr.held.use (f.full_ok j (Nat.zero_le m) hb hc.good.base)
  exact (pair_meets hs (hr.point.pair hr.probe).meets).weaken le_rfl
    (max_eq_left (Nat.zero_le _)).le

def decideNext (k : Registers A s d n) (T : Assets f d m p) (j : Design m n p)
    (hb : s.delay ≤ j.block) (next : Tail d n m p) :
    ∀ i : Outcome s, Flow (Both A (Outcome.wire n i)) (End (m := m) (p := p) n)
  | .gain => .send none .snd
  | .rest => .send (some s.Y) (.seq .fst (readOut k f j hb))
  | .moved e => proceed (e := e) ⟨k.pull .fst,.snd⟩ T j hb next

theorem decided {i : Outcome s} {W : Outcome.wire n i K} (hp : Costs b j T)
    (hr : k.Reads g a z x L C R v l) (hc : Sitting f j s g c u h z x L C R v l)
    (hq : Roof g u h x L C R) (hb : s.delay ≤ j.block)
    (hn : s.Y.potential ≤ N) (hs : Certified b j f g c u h z N next)
    (hi : Outcome.Verdict f j s g c u h x L C R v l.u i W w) :
    Flows g (decideNext k T j hb next i) (a,W)
      (fun r y l => Goal b j g c u (.run s) x L C R r y (w+l))
      (peak f j d c u h) := by
  cases i with
  | gain =>
    rw [decideNext]
    obtain ⟨hg,hy,hw⟩ := hi
    have hh : w ≤ win b j := by
      rcases hw with hw|⟨o,e,ho,hw⟩
      · exact hw.trans (hp.first hc.fits)
      · exact hw.trans (hp.positive hc.fits ho)
    exact Flows.send (w := 0)
      ((Ref.snd g a W).meets.weaken le_rfl (Nat.zero_le _))
      ⟨⟨hg,hy⟩,hh.trans ((Nat.le_add_right ..).trans (Nat.le_add_left ..))⟩
  | rest =>
    rw [decideNext]
    obtain ⟨_,o,ho,hw⟩ := hi
    have he := (Ref.fst g a W).use (readOut_ok hr hc hb)
    have hm := (Nat.add_le_add_right hw _).trans (hp.final hc.fits ho.2.1 ho.2.2)
    exact Flows.send (he.weaken le_rfl (le_trans (le_max_right ..) (le_max_right ..)))
      ⟨finished hc ho,hm.trans ((Nat.le_add_right ..).trans (Nat.le_add_left ..))⟩
  | moved e =>
    obtain ⟨o,y,S,F,H,ho,hm,hW,hw⟩ := hi
    subst W
    let M : Crossing e d n K := ⟨z,x,y,L,C,R,v,l,S,F,H⟩
    have hM : M.Correct f j g c u h := Crossing.crossed hc hq hm ho
    have hf := Ref.fst (B := e.Parcel n) g a M.parcel
    exact proceeded hp hM (k := ⟨k.pull .fst,.snd⟩)
      ⟨hr.pull hf,Ref.snd ..⟩ hq ho hw hb hn hs

end Rank2.Forest.Epoch.Loop

