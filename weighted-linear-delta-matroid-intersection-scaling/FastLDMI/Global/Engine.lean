import FastLDMI.Global.Dispatch

/-! # A deterministic labeled graph of the same physical execution -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

variable {s s' : Labeled T I K W} {p : Driver T I K W} {v : Vouchers} {z : Zone}
  {r r' : Runtime T I K W} {q : Request T W} {P : Finset W} {a : W → ℕ}
  {δ : T → ℤ} {G : Square T I K}

open Action Pulse

variable {t m : ℕ} {cpu : Machine t m I K} {dsk : Runtime (Fin t) I K (Fin m)}
  {cell : State t m I K} {node : Frame t m I K}

open Numeric.Machine

/-- Some postconditions include existentially quantified charts. Their
witnesses live entirely in the second projection of the state. -/
def inferFace (r : Runtime T I K W) (y : Face T I K) (post : Face T I K → Prop) :=
  (Lower.annotate r.seed r.digits y post r.mem).label

theorem inferred (r : Runtime T I K W) (y : Face T I K) {post : Face T I K → Prop}
    (h : ∃ y', Mounted r.seed r.digits y' r.mem ∧ post y') :
    Mounted r.seed r.digits (inferFace r y post) r.mem ∧ post (inferFace r y post) :=
  Lower.annotate_ok y h

theorem inferred_clean (r : Runtime T I K W) (y : Face T I K) {post : Face T I K → Prop}
    (h : Mounted r.seed r.digits y' r.mem) (c : Clean r.mem.snap) (w : post y')
    (g : ∀ x, post x → Numeric.Valid A r.digits B x) :
    inferFace r y post = y' := by
  have v := inferred r y (post:=post) ⟨_,h,w⟩
  exact Lower.clean_unique c v.1 h (g _ v.2) (g _ w)

def tag (p : Driver T I K W) (y : Face T I K) (r : Runtime T I K W) :
    Request T W → Face T I K
  | .reset => y.reset
  | .watch => y.watch univ
  | .batch => inferFace r y fun x => ∃ b, Face.Marked p.data y start x b
  | .maximum => inferFace r y y.Maximum
  | .consume m => inferFace r y (y.Consume m)
  | .prepare _ => inferFace r y (y.Open true)
  | .release => inferFace r y (y.Open false)
  | .sizes | .width .. | .align _ => y
  | .raise _ _ _ δ => y.raise δ

def labeled (p : Driver T I K W) (y : Face T I K) (r : Runtime T I K W)
    (q : Request T W) : Labeled T I K W :=
  ⟨r,tag p y r q⟩

variable [DecidableEq K]

def executeGraph (p : Machine t m I K) : Operation (Fin t) (Fin m) (State t m I K) :=
  fun i y c =>
    execute p i.1.1 i.2.raw i.1.2 y.raw c ∧ y.label = tag p i.2.label y.raw i.1.2

def engine (p : Machine t m I K) : Engine t m I K (State t m I K) :=
  ⟨views ..,executeGraph p,p.data,p.n,p.cut⟩

theorem graph (x : Frame t m I K) {q : Request (Fin t) (Fin m)}
    {r : Runtime (Fin t) I K (Fin m)} {y : Face (Fin t) I K}
    (e : command cpu x.tree x.raw.raw q r d)
    (a : tag cpu x.raw.label r q = y) :
    (engine cpu).call x q ⟨r,y⟩ (16+d) := ⟨entered e,a.symm⟩

theorem engine_det (w : Rack.Serves cpu.high (Fin m) cpu.data cpu.n R τ fee)
    (a : Motion.Widths cpu.motion cpu.data (List.finRange m) cpu.n cpu.scale κ)
    (b : Motion.Moves cpu.motion cpu.data (List.finRange m) cpu.n cpu.scale κ) :
    Numeric.Deterministic (engine cpu).op := by
  rintro ⟨⟨B,q⟩,z⟩ ⟨x,i⟩ ⟨y,j⟩ f g ⟨e,u⟩ ⟨h,v⟩
  have k : Unique (execute cpu B z.raw q) := by
    apply Unique.chain
    · apply unique_calc
    intro r
    exact command_det (cpu:=cpu) w a b B r q
  obtain ⟨rfl,rfl⟩ : x = y ∧ f = g := k e h
  have m : i = j := u.trans v.symm
  cases m
  exact ⟨rfl,rfl⟩

/-- Erasing labels preserves all raw inputs, outputs and exact ticks,
regardless of whether the precondition of the request holds. -/
theorem erase_labels (p : Machine t m I K) (B : HeapTree t m) (x : State t m I K)
    (q : Request (Fin t) (Fin m)) (r : Runtime (Fin t) I K (Fin m)) (c : ℕ) :
    (∃ y, (engine p).call ⟨B,x⟩ q ⟨r,y⟩ c) ↔ execute p B x.raw q r c :=
  ⟨fun ⟨_,a⟩ => a.1,fun a => ⟨tag p x.label r q,a,rfl⟩⟩

theorem engine_good {A : Mat (Axes (Fin t) I) K}
    (e : (engine cpu).Good node A α) :
    Stored node.tree node.raw ∧ Numeric.Valid node.raw.raw.seed
      node.raw.raw.digits node.tree node.raw.label := by
  have s : Stored node.tree node.raw := e.stored
  exact ⟨s,s.valid e.valid⟩

theorem engine_ready {A : Mat (Axes (Fin t) I) K}
    (e : (engine cpu).Normal node A α) (p : 0 < ((engine cpu).live node).card) :
    node.tree.Ready node.raw.label.chart.live :=
  e.ready p

end
end FastLDMI.Global
