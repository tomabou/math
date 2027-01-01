import FastLDMI.Audit.Epoch.Combine

/-! The table-consulting pass on the desk logs is replayed concretely.
Subsequent packet decoding uses the original mask computations and the
delayed row handles accounted for at final support reconstruction. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

namespace ReplayMarks
open MM (Result)
variable {r : LocalData I K} {M : I → I → K} 
    {d : Digest I X K} {t u : Result (List (Reply I K))} {rs : (List (Reply I K))}

def step (r : LocalData I K) (M : I → I → K) (w : Zone I X K)
    (d : Digest I X K) (ps : List (PacketLog I X K)) :=
  let a := collectLoop r M w d.2
  let b := packetList w ps
  let c := restoreMissing d.1 b.value
  Result.mk c.value (fields 2+callWith 2+a.cost+fields 2+callWith 3+b.cost+callWith 2+c.cost+produce 1)

def Layer (r : LocalData I K) (M : I → I → K) (w : Zone I X K)
    (d : Digest I X K) (rs : (List (Reply I K))) (u : Result (List (Reply I K))) :=
  ∃ ps, Reading (collectLoop r M w d.2).value rs ps ∧ u = step r M w d ps

theorem Layer.unique (x : Layer r M w d rs t) (y : Layer r M w d rs u) : t = u := by
  obtain ⟨_,x,rfl⟩ := x
  obtain ⟨_,y,rfl⟩ := y
  rw [x.unique y]

theorem layer_paid (h : collectLoop r M w d.2 = Scalar.collectLoop w d.2)
    (x : LayerRun w d rs u) : Layer r M w d rs u := by
  obtain ⟨ps,x,rfl⟩ := x
  exact ⟨ps,by rw [h];exact x,by rw [step,h];rfl⟩

inductive Layers (r : LocalData I K) (M : I → I → K) (w : Zone I X K) :
    Finset I → List (Finset I) → (Dossier I X K) → Result (List (Reply I K)) → Prop
  | bottom {L es} : Layers r M w L [] ⟨[],es⟩ (startLower (sourceLoop w es))
  | more {L H hs d a t u} :
      Layers r M w (L \ H) hs d t → Layer r M ((w.atLive L).slab H) a t.value u →
      Layers r M w L (H::hs) (d.add a) (liftLower t u)

theorem Layers.unique {doc : Dossier I X K} (h : Layers r M w L hs doc t) (g : Layers r M w L hs doc u) : t = u := by
  generalize e : doc = d' at g
  induction h generalizing u d' with
  | bottom => cases g;cases e;rfl
  | @more L H hs d a t y h k ih =>
    cases g with
    | @more _ _ _ d' a' t' u' v b =>
      have n : a = a' ∧ d = d' := by
        cases d;cases d';simp [Dossier.add] at e ⊢;tauto
      obtain ⟨rfl,rfl⟩ := n
      obtain rfl := ih d rfl v
      rw [k.unique b]

theorem Data.read {doc : Dossier I X K} (p : Data r M w L hs doc) (h : LayersRun w L hs doc t) :
    Layers r M w L hs doc t := by
  generalize e : doc = d' at p
  induction h generalizing d' with
  | bottom => cases e;exact .bottom
  | @more L H hs d a t y h k ih =>
    cases p with
    | @more _ _ _ d' a' v b =>
      have n : a = a' ∧ d = d' := by
        cases d;cases d';simp [Dossier.add] at e ⊢;tauto
      obtain ⟨rfl,rfl⟩ := n
      exact .more (ih _ rfl v) (layer_paid b k)

def ReadBack (r : LocalData I K) (M : I → I → K) (w : Zone I X K)
    (hs : List (Finset I)) (bs : List (Bid D I K)) (data : (List (BidEvent I X K D) × Dossier I X K)) (q : Result (Resolution D I K)) :=
  ∃ t, Layers r M w w.live hs data.2 t ∧ q = finishRead w bs data t

variable {bs : List (Bid D I K)} {data : (List (BidEvent I X K D) × Dossier I X K)} {p₀ p₁ : Result (Resolution D I K)}

theorem ReadBack.unique (x : ReadBack r M w hs bs data p₀)
    (y : ReadBack r M w hs bs data p₁) : p₀ = p₁ := by
  obtain ⟨_,x,rfl⟩ := x
  obtain ⟨_,y,rfl⟩ := y
  rw [x.unique y]

theorem readback (p : Data r M w w.live hs data.2) (h : Scalar.ReadBack w hs bs data p₀) :
    ReadBack r M w hs bs data p₀ := by
  obtain ⟨_,x,rfl⟩ := h
  exact ⟨_,p.read x,rfl⟩

end ReplayMarks

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
