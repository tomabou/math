import NR15.Root.BeginRun

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}


open Fare
variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {U₁ : Finset I} {c₁ : ∀ i, Y i}

variable {s₁ : Phase.Pair F} {thin₁ sum₁ bill₁ : ℕ}
    {p₃ q₃ p₄ q₄ L₀ : ℕ} {u₄ u₅ u₆ : Place (Axis I Y) F}
    {J₁ : Job F (TF.Request F) (Loom.Package F)}
open Gallery

variable {φ : ℕ → Axis I Y} {d : ℕ}
    (w : Board.Setup M W o rank γ id v)
    (basis : Fare.Basis N Q₀ R g G H₁ ε)
    (settings : Phase.Settings N R g ε v H₀)
    (space : Space (total v) N Q₀ R L₀)
    (nc : NoCycle (remaining M o o ∅) rank o o)
    (size : (complex Y).card ≤ R)
    (named : Named (slot v id) (color γ) (namesOf Y (W \ ∅)) v (2*N+1) φ)
    (sound : TF.Sound F J₁)
local notation "jKit" => Band.kit N Q₀ G H₁
local notation "act" => stars I rank o
local notation "own₀" => Begin.owner I rank o
local notation "start" => Phase.opening v

include w basis settings nc space size sound
set_option maxHeartbeats 1200000 in
theorem start_run (δ : 0 < ε) (pos : 0 < total v) :
    let level := Tax.bank N Q₀ R g G H₁ ε
    let desk := chamber v start
    let stages := Tax.Stage M W ∅ ∅ o o o rank γ id v N Q₀ R g G H₁ L₀ ε H₀ start own₀
    ∃ z u c n,
      stages z u c N Q₀ 0 0 0 1 ∧
      Tax.deposit jKit own₀ (color γ) u N Q₀ ≤ 15*(N*Q₀) ∧
      (Begin.job δ J₁).Runs (Tax.pack v jKit R g) (Tax.run v jKit R g start z u c N Q₀ true) n ∧
      ∀ W', Fare.Peak R g W' →
        (n:ℝ) + Haul.balance jKit (level W') desk z.c c ≤
        Tax.charge N Q₀ R g G H₁ (capacity v) ε W' 2 (10*(N*Q₀)) 0 := by
  intro level desk stages
  obtain ⟨φ,named⟩ := names w pos (Nat.succ_pos (2*N))
  let z := startPlace v (2*N+1) φ
  have e := basis.setup basis.origin
  have a := accurate w basis settings named
  have fit : Tax.rate Q₀ R g 1 (consume v start z.c) :=
    basis.fits basis.origin (Tax.origin (v:=v) (o:=o) basis).inside
  obtain ⟨ans,T,launch,y,live,time⟩ :=
    (Fare.context e).launch a (Fare.rates e fit)
  rw [exact_mask y] at live time
  obtain ⟨u,job,cur,room,d,flow,scope,blank⟩ :=
    issue_first w basis settings space nc size named sound δ
  have timed := Begin.run basis settings φ launch job
  have limits := bounded w size (black_le w basis settings)
  have p : (act).card ≤ N := limits.1.trans (by have := settings.room;omega)
  have q : (Cargo.rich own₀ (color γ) act).card ≤ Q₀ := limits.2.trans
    ((show 2*R ≤ 4*R by omega).trans space.pay)
  have q₀ := (Cargo.dark_le (χ:=color γ) (S:=act) (h:=own₀)).trans q
  have old := first w named N
  have put : stages z u ans.2 N Q₀ 0 0 0 1 :=
    ⟨Phase.Progress.start N R g ε H₀ w,Tax.origin basis,w.new,scope,
      old.1,old.2,cur,blank,flow.weaken p q,room,live⟩
  have paid := deposit (h:=own₀) (χ:=color γ) (N:=N) (Q:=Q₀) G H₁ u le_rfl le_rfl
    (by have := room.space;omega) (by have := room.dark;omega)
  refine ⟨z,u,ans.2,_,put,paid,timed,?_⟩
  intro W' r
  have z₀ : 0 ≤ T := le_trans (by positivity) launch.1
  exact Fare.post_expand (D:=consume v start z.c) e (basis.setup r)
    (basis.mono basis.origin r.pos) (Fare.posted e settings.room p q₀ z₀ time)

end NR15.Root.Board.Begin
