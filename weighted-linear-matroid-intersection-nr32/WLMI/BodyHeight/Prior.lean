import WLMI.BodyHeight.Builders

/-! # Recording the provenance of an operand across consecutive subprograms -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m : ℕ} {x y : V} {a b c : Twin.Tree} {o : Instruction}
  {L R : List Event}

def ev (c : Twin.Tree) (x : V) := (observe c x).events
def out (c : Twin.Tree) (x : V) := (observe c x).erase.eval.1

theorem ev_seq (a b : Twin.Tree) (x : V) :
    ev (.seq a b) x = ev a x ++ ev b (out a x) := by
  unfold ev out
  rw [observe,events_bind]

theorem out_seq (a b : Twin.Tree) (x : V) :
    out (.seq a b) x = out b (out a x) := by
  unfold out
  rw [observe,result_bind]

theorem ev_pair (a b : Twin.Tree) (x : V) :
    ev (.pair a b) x = ev a x ++ ev b x := pair_events ..

theorem out_pair (a b : Twin.Tree) (x : V) :
    out (.pair a b) x = .prod (out a x) (out b x) := pair_result ..

theorem ev_atom (o : Instruction) (x : V) : ev (.atom o) x = [(o,x)] := atom_events ..

theorem out_atom (o : Instruction) (x : V) : out (.atom o) x = o.apply x := atom_result ..

theorem pass.increase {S T : V → Prop} (h : pass S S L x) (g : ∀ z, S z → T z) :
    pass T T L x := by
  induction L generalizing x with
  | nil => exact g _ h
  | cons e es ih =>
    rw [pass] at h ⊢
    rcases h with h|⟨hx,hc,hi⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨hx.mono (fun _ h => ih h),hc.mono g,hi⟩

theorem Level.embed (h : Level w u L d x) (l r : List Event) :
    Level w u (l ++ L ++ r) d x := by
  induction d generalizing x with
  | zero => exact h
  | succ d ih =>
    rw [Level] at h ⊢
    rw [List.reverse_append,List.reverse_append]
    exact ((h.increase (fun _ hy => ih hy)).append _).prepend _

theorem Level.extend (h : Level w u L d x) (r : List Event) :
    Level w u (L ++ r) d x := h.embed [] r

theorem Args.extend (h : Args (Level w u L d) x) (r : List Event) :
    Args (Level w u (L ++ r) d) x := h.mono (fun _ hy => hy.extend r)

theorem Tame.after (h : Tame w u d c) (g : Segment w u d L) (x : V) :
    Segment w u d (L ++ ev c x) := g.append (h x)

theorem Segment.finish (h : Segment w u d (L ++ ev c x))
    (g : Controlled (Level w u (L ++ ev c x) d) (o,out c x)) :
    Segment w u d (L ++ ev (.seq c (.atom o)) x) := by
  rw [ev_seq,ev_atom,← List.append_assoc]
  exact h.snoc (fun s t => g.mono (fun _ hy => hy.embed s t))

structure Made (w : Fin n → ℚ) (u d : ℕ) (L : List Event) (c : Twin.Tree) (x : V) : Prop where
  safe : ∀ {k}, d ≤ k → Segment w u k L → Segment w u k (L ++ ev c x)
  result : Args (Level w u (L ++ ev c x) d) (out c x)

theorem Made.mono (h : Made w u d L c x) (hd : d ≤ m) : Made w u m L c x :=
  ⟨fun he => h.safe (hd.trans he),h.result.mono (fun _ hy => hy.mono hd)⟩

theorem Factor.after (h : Factor w u d c) (L : List Event) (x : V) :
    Made w u d L c x := by
  refine ⟨fun he g => (h.tame.mono he).after g x,?_⟩
  simpa only [List.append_nil,ev,out] using h.result x L []

theorem Made.pair (h : Made w u d L a x)
    (g : Made w u d (L ++ ev a x) b x) : Made w u d L (.pair a b) x := by
  constructor
  · intro k hk hs
    rw [ev_pair,←List.append_assoc]
    exact g.safe hk (h.safe hk hs)
  · rw [ev_pair,out_pair,←List.append_assoc]
    exact .prod (h.result.extend _) g.result

theorem Made.step (h : Made w u d L a x) (o : Instruction) :
    Made w u (d+1) L (.seq a (.atom o)) x := by
  constructor
  · intro k hk hs
    have hd := (Nat.le_succ _).trans hk
    exact (h.safe hd hs).finish (controlled (h.result.mono (fun _ hy => hy.mono hd)))
  · rw [ev_seq,out_seq,ev_atom,out_atom,←List.append_assoc]
    exact Level.step (h.result.extend _) (by simp)

theorem Segment.seq (h : Segment w u d (L ++ ev a x ++ ev b (out a x))) :
    Segment w u d (L ++ ev (.seq a b) x) := by
  rwa [ev_seq,←List.append_assoc]

theorem Segment.pair (h : Segment w u d (L ++ ev a x ++ ev b x)) :
    Segment w u d (L ++ ev (.pair a b) x) := by
  rwa [ev_pair,←List.append_assoc]

theorem First.aggregate (g : Args (First w u L) x) (ho : Ordinary o) :
    First w u (L ++ [(o,x)]) (o.apply x) := by
  simp only [First,Level,List.reverse_append,List.reverse_singleton,List.singleton_append,pass]
  exact Or.inr ⟨g,ho ..,.here⟩

end WLMI.BodyHeight
