import NR15.Flag.WarmBoard
import NR15.Flag.WarmProbes
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {a : Fold.Panel F} {U : Type} {job : Reprice.Task U N} {f : Fin m → U}
    {q q₀ q₁ : Fold.Slot x}

variable {δ : ℝ} {C : Relay.Solver F} {A : Matrix (Fin N) (Fin N) F}
    {r : Profile a x job f} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {V : Publication F N (Fin m)}
    {ξ σ τ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {E : Pullback F N} {Ψ : ℕ → Dual F (Fin N → F)}
    {alt : Alt A} {clock₀ cut : ℕ}
    {Y₀ : Fin N → Fin N → F} {P Q : Mix.Reg F N}
    {z₀ : Mem Card} {Z : TagTree.Array} {G L₀ L₂ : Grid F} {M₀ : Mix.Shelf}
    {seed : Chamber.Cell F N m}


namespace Signal
abbrev Input (F : Type) := Bool × Note F
def old (u : Input F) : Wharf.Form F := u.2.1.1.1.1.1.1
def arg (u : Input F) : Wharf.Input F := (old u,Wharf.center (old u).2)
def dark (u : Input F) := (Wharf.read (arg u)).2
def light (u : Input F) : Bundle.Packet := u.2.2.1.1.1.1.2.1.1
def packet (u : Input F) := if u.1 then light u else dark u
def priced (u : Input F) (v : Bundle.Packet) (b : ℝ) :=
  1 ≤ b ∧ (Bundle.count (packet u):ℝ) ≤ b ∧ v = packet u

theorem paid_packet : Bill F (priced (F:=F)) := by
  have a : Bill F (fun x : Input F => fun y t => 1 ≤ t ∧ y = light x) := by
    apply Bill.uniform
    intro I x y T h
    exact (((show Fixed F (light (F:=F)) by circuit).paid x
      (fun i => (h i).1))).congr (fun i => (h i).2.symm)
  have b : Bill F (fun x : Input F => fun y t => 1 ≤ t ∧
      (Bundle.count (dark x):ℝ) ≤ t ∧ y = dark x) := by
    apply Bill.uniform
    intro I x y T h
    have l : Budget T := fun i => (h i).1
    have e := (show Fixed F (arg (F:=F)) by circuit).paid x l
    exact (e.seq (Wharf.paid_read.app l (fun i => (h i).2.1))).snd.congr
      (fun i => (h i).2.2.symm)
  apply Bill.by_flag Prod.fst Fixed.var.fst a b
  intro x y t g
  refine ⟨g.1,fun e => ⟨g.1,?_⟩,fun e => ?_⟩
  · simpa [packet,e] using g.2.2
  simpa [priced,packet,e] using g

abbrev Tour (F : Type) := ℕ × Sail.Table × Cassette.History F
def atInput (a : Tour F) (i : ℕ) : Input F :=
  ((a.2.1.2.2 i).2,note a.2.2 i)
def blank : Bundle.Packet := ((0,fun _ => 0),fun _ => false,fun _ => 0,fun _ => 0)
def frames (a : Tour F) :=
  tab blank (a.1+1) (fun i => packet (atInput a i))
def seen (a : Tour F) := Mix.Pack.shelf (a.1,frames a)

def Small (a : Tour F) (m : ℕ) :=
  ∀ i ≤ a.1, Bundle.count (packet (atInput a i)) + 1 ≤ m

variable {ι : Type} {u : ι → Tour F} {T U₁ : ι → ℝ} {b : ι → ℕ}
    (bud : Budget T) (step₁ : Budget U₁) (fits : ∀ i, Small (u i) (b i))
    (top₁ : ∀ i, (b i:ℝ) ≤ U₁ i) (area₁ : ∀ i, (((u i).1+1:ℕ):ℝ)*U₁ i ≤ T i)
include bud step₁ fits top₁ area₁

theorem paid_frames : Paid F u (frames ∘ u) T := by
  let n := fun i => (u i).1+1
  have c : Fixed F (fun z : Tour F => z.1+1) := by circuit
  refine Paid.tabulate (n:=n) (f:=fun i j => packet (atInput (u i) j))
    bud step₁ 1 (fun i => by simpa [n] using area₁ i) (c.paid u bud)
    ((show Fixed F (fun _ : Tour F => blank) by circuit).paid _ bud) ?_
  have v : Budget (fun j : Tick n => U₁ j.1) := fun _ => step₁ _
  have m : Fixed F (fun z : Tour F × ℕ => atInput z.1 z.2) := by circuit
  refine (m.paid (fun j : Tick n => (u j.1,j.2.val)) v).seq (paid_packet.paid ?_)
  intro j
  exact ⟨v _,(Nat.cast_le.mpr ((Nat.le_succ _).trans
    (fits j.1 _ (Nat.le_of_lt_succ j.2.isLt)))).trans (top₁ _),rfl⟩

theorem paid_seen : Paid F u (seen ∘ u) T := by
  have p := (Fixed.var.fst.paid u bud).pair (paid_frames bud step₁ fits top₁ area₁)
  refine p.seq (Mix.Pack.paid_shelf bud ?_)
  intro i
  have h : Mix.Pack.effort ((u i).1,frames (u i)) ≤ ((u i).1+1)*b i := by
    unfold Mix.Pack.effort
    apply le_trans (b:=∑ _j ∈ range ((u i).1+1), b i)
    · refine sum_le_sum fun j h => ?_
      have e : j < (u i).1+1 := mem_range.mp h
      dsimp only
      rw [frames,tab_in _ _ e]
      exact fits i _ (Nat.le_of_lt_succ e)
    simp
  exact (Nat.cast_le.mpr h).trans (by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (top₁ i) (by positivity)).trans (area₁ i))

end Signal
end NR15.Flag.Aux.Vessel

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {a : Fold.Panel F} {U : Type} {job : Reprice.Task U N} {f : Fin m → U}
    {q q₀ q₁ : Fold.Slot x}

variable {δ : ℝ} {C : Relay.Solver F} {A : Matrix (Fin N) (Fin N) F}
    {r : Profile a x job f} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {V : Publication F N (Fin m)}
    {ξ σ τ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {E : Pullback F N} {Ψ : ℕ → Dual F (Fin N → F)}
    {alt : Alt A} {clock₀ cut : ℕ}
    {Y₀ : Fin N → Fin N → F} {P Q : Mix.Reg F N}
    {z₀ : Mem Card} {Z : TagTree.Array} {G L₀ L₂ : Grid F} {M₀ : Mix.Shelf}
    {seed : Chamber.Cell F N m}

variable (env : Atlas δ C A r pay s V ξ σ τ code t₀ pick E Ψ alt R h S L J l clock₀)
    (ready₁ : Supply a p q V s E Ψ ξ Y₀ P Q code t₀ z₀ Z cut L₀)
    (first : Beat p q q₀ false 0)
    (skiff : Skiff a p q₀ s V E code t₀ pick z₀ Z Y₀ Q seed)
    (clear : Mix.Away P (Mix.armShelf seed.packet))
    (index₀ : Mix.Indexed M₀ P)
    (valid : Mix.consistent P)
    (old : Mix.Covers (Wedge.Form.val (matrixForm alt)) P P G)

local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "dock₀" => (Wharf.beginAt aim₀)
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "first₀" => (Sail.sailing a z₀ aim₀ q₀)
local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)
local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "crew₀" => (Sail.peers p q s E ξ Q Y₀ agenda₀ pick)
local notation "list₀" => (Sail.listing survey₀)
local notation "form₀" => (Wedge.Form.val (matrixForm alt))
local notation "table₁" => (Mix.armShelf (Chamber.Cell.packet seed))
local notation "alias₁" => (cargo E seed)
local notation "join₁" => (Mix.union M₀ table₁)
local notation "pre₁" => (P ⊔ alias₁)
local notation "key₁" => (Splice.mark first₀)
local notation "aud₁" => (Splice.audience (Fold.book x,Fin.val q₀))
local notation "tests₁" => (Mix.Relabel.tests aud₁ table₁ key₁ L₀)
local notation "cover₁" => (Mix.Relabel.copy M₀ table₁ key₁ G)
local notation "new₁" => (Ramp.refill p q (Prod.fst code) t₀ 0 E seed)
local notation "stand₁" => (resting (Chamber.Cell.pivot seed) new₁)
local notation "inv₁" =>
  (Inv C A r pay s V ξ code t₀ pick E Ψ q crew₀ cut z₀ Z L₂ seed J l header₀)

variable {d c : Bool} {v : Fin N → F}
variable {T₀ : Mem (Station.Node F N)} {D₀ : Mem (Station.Stroke F N)}
    {x₀ : State F}
    (init₁ : T₀ 0 = Ramp.refill p q code.1 t₀ 0 E seed)
local notation "all₁" => (Ramp.Rack.scope crew₀ 0 (Ridge.finish p q))
local notation "start₁" => ((header₀,live z₀ Z tests₁ seed,startup F (Chamber.Cell.packet seed)) : State F)
local notation "end₁" => (Ridge.finish p q)
local notation "length₁" => (Ridge.finish p q - t)
local notation "work₁" => (Cascade.Solve (act C δ) (Ramp.Bridge.move view δ))
local notation "cut₁" => (Ramp.toll δ (Prod.fst code) R h S L p q (Ramp.law D₀) 0 t length₁)
local notation "full₁" => (Ramp.price δ (Prod.fst code) R h S L p q)
local notation "depth₁" => (logFactor (S*h)+1)
local notation "request₁" => (((t,length₁,G),x₀) : Task F)



open NR15.Flag.Ordered.Pale
variable {D : Station.Stroke F N} {W₀ W₁ : Chamber.Cell F N m}
   {B B₁ : TagTree.Array} {u : Note F} {c₁ : Bool}
   {H : Mem Card} {w₀ : Cassette.Record F}
   {X₀ : Mem (Chamber.Cell F N m)} {L₁ : Grid F} {B' : Mem (Mix.Reg F N)}

include env
theorem Saved.packet (v : Saved C A r pay s V ξ code t₀ pick E Ψ q₀ c₁ W₀ W₁ D B B₁ u) :
    Signal.packet (c₁,u) = W₀.packet := by
  let aim := Sail.heading code r.sound t₀ pick q₀
  have h := v.issued
  cases c₁
  · obtain ⟨k,_,_,_,e,_⟩ := h
    obtain ⟨U,H',f',D',R',p',h',P',T',z,q',k',b,d,w,θ,t,c,_,_,_,_,_,_,p,_⟩ := k
    obtain ⟨j,_,g⟩ := Bottom.elect r c (env.worth q₀)
    have e₁ : Wharf.center aim = Bottom.name j := congrArg Fin.val g.symm
    change Wharf.packet u.1.1.1.1.1.1 (Wharf.center u.1.1.1.1.1.1.2) = _
    rw [e,p]
    change Wharf.packet (Sail.sailing a _ aim q₀) (Wharf.center aim) = _
    unfold Wharf.target
    rw [e₁]
    exact congrArg Prod.snd (Bottom.at_row (U₀:=u.1.1.1.1.1.1.1.2.2)
      (p₀:=aim) (n:=Wharf.beginAt aim) r c j).symm
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,v,_⟩,_⟩ := h
  exact v.symm

theorem Saved.smaller (g : Beat p q q₀ c₁ n)
    (v : Saved C A r pay s V ξ code t₀ pick E Ψ q₀ c₁ W₀ W₁ D B B₁ u) :
    Bundle.count W₀.packet+1 ≤ Ridge.rows p q false := by
  apply v.ready.size
  intro i y
  apply g.sub.2.2
  apply Fold.shrink
  rw [v.tip,v.place] at y
  cases c₁
  · obtain ⟨i,m₀,_⟩ := (env.worth q₀).1
    obtain ⟨hi,bi⟩ := mem_filter.mp m₀
    exact Fold.in_core.mpr (Fold.within p (Fold.in_core.mp hi) bi (Nat.le_succ _) y)
  exact Fold.in_core.mpr y

local notation "tour₁" => ((t,Sail.plan (Ridge.index x,Fin.val q),Prod.snd w₀) : Signal.Tour F)
local notation "pool₁" => (Mix.Pack.shelf (t,Station.Node.list ∘ T₀))

variable (pos₁ : Position C A r pay s V ξ code t₀ pick E Ψ q B'
      cut z₀ Z L₂ seed J l (Ridge.finish p q) T₀ D₀ X₀ H B L₁ w₀)
    (partial₁ : t < Ridge.finish p q)
include pos₁ partial₁

theorem Atlas.at_signal (i) (h : i ≤ t) :
    Signal.packet (Signal.atInput tour₁ i) = (T₀ i).list ∧
      Bundle.count (Signal.packet (Signal.atInput tour₁ i)) + 1 ≤ Ridge.rows p q false := by
  have b := actual (h.trans_lt partial₁)
  obtain ⟨W,Z,Z₁,b₁,t₁,_⟩ := pos₁.log.saved i b.bound _ _ b
  have a₂ : (T₀ i).list = W.packet := by
    rw [pos₁.past i b.bound.le]
    exact congrArg Pulse.Face.table t₁
  change Signal.packet (((Sail.plan (Ridge.index x,q.val)).2.2 i).2,note w₀.2 i) = _ ∧
    Bundle.count (Signal.packet (((Sail.plan (Ridge.index x,q.val)).2.2 i).2,note w₀.2 i)) + 1 ≤ _
  rw [(Sail.locate b).2]
  dsimp only
  rw [Saved.packet env b₁,a₂]
  exact ⟨rfl,Saved.smaller env b b₁⟩

theorem Atlas.signal :
    Signal.Small tour₁ (Ridge.rows p q false) ∧ Mix.Same (Signal.seen tour₁) pool₁ := by
  refine ⟨fun i h => (env.at_signal pos₁ partial₁ i h).2,?_⟩
  have g (i) (h : i ≤ t) : Signal.frames tour₁ i = (T₀ i).list := by
    rw [Signal.frames,tab_in _ _ (show i < t+1 by omega)]
    exact (env.at_signal pos₁ partial₁ i h).1
  constructor
  · exact Mix.classify_orderly
  intro c j
  rw [Signal.seen,Mix.Pack.name,Mix.Pack.name,Weave.mem_saved,Weave.mem_saved]
  dsimp only [Function.comp_apply]
  constructor <;> rintro ⟨i,e,m⟩
  · exact ⟨i,e,by rwa [g _ e] at m⟩
  exact ⟨i,e,by rw [g _ e];exact m⟩
end NR15.Flag.Aux.Vessel
