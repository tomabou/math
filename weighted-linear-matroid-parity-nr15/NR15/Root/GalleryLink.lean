import NR15.Root.GalleryCommit
import NR15.Root.GalleryWPStep
import NR15.Root.GalleryRoundRun
import NR15.Root.GalleryPeriod

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Gallery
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

variable (w : Accepted M W U o a rank γ id v s₀ h N kit u u₂ u₁ p₁ q₁ p₀ q₀ Q i x P H rep k₀ m)
include w

variable (d : Delivered (remaining M o a U) rank o a u₂.S (W \ U) u₂.V u₂.e i x P b Z)
    (pre : Phase.Seen M W U o a rank γ id v s₀.1)
    (nc : NoCycle (remaining M o o ∅) rank o o)
include d pre

open Display

variable {z' : Carrier.Notes F} {D' : Port.Factors F} {mask : Mem Bool}
    (hz : z'.1 = (Cargo.notes u₂.c).1)
    (hd : Display.Printed (remaining M o b (U ∪ Z))
      (activeSet rank o b u₂.S ∪ namesOf Y ((W \ U) \ Z)) (slot v id) (color γ)
      (capacity v) (Cargo.mass u₂.c) z' D')
    (p' : Phase.Period M W U V₀ o a c rank γ id v s₀)

open Hall
variable {J' : Finset ℕ}

variable {L₀ : ℕ}
    (setup : Phase.Settings N R G ε v H₀)
    (pr : Phase.Progress M W U V₀ o a c rank γ id v N R G ε H₀ s₀ thin sum bill)
    (seed : Admissible rank o a (W \ U) id γ v s₀.1.1 s₀.1.2)
    (size₀ : Cargo.mass u₁.c ≤ N)
    (size₂ : Cargo.mass u₂.c ≤ N)
    (bp : u₂.p ≤ N*L₀) (bq : u₂.q ≤ R*L₀)

variable {jv : ℕ → Axis I Y → F} {Y₁ : ℕ → Finset (Axis I Y)}
    (entry : Prepared M W (U ∪ Z) o b rank γ id v (Turn.receipt
      (Turn.ticket R G v s₀ (assign ((v,u₁.c),u₁.d,rep)))).1.2.2
      (activeOwner rank o b u₂.S) (activeSet rank o b u₂.S) N R ε X₀)

variable {J₁ : Job F (TF.Request F) (Loom.Package F)}
    (sound : TF.Sound F J₁)

variable {L₁ p₃ q₃ : ℕ} {cache₁ : Gate.Track.Cache F} {T₀ : ℝ}
    {u₄ u₅ : Place (Axis I Y) F}

variable {X₁ : ℕ}
    (base : Drive.Setup (remaining M o a U) h (priority I rank) (slot v id) (color γ)
      (namesOf Y (W \ U)) (world rank o a (W \ U)) N (valid rank o a (W \ U) id v)
      (chamber v s₀) u₄ u p₃ q₃ kit level ε X₁ R k₁)
    (running : Running kit level (Cargo.panel u₄.c) (consume v s₀ u₄.c) cache)
    (reply : Haul.Reply kit u₄ u₁ (chamber v s₀) (p₃+p₀) (q₃+q₀)
      (Pipe.plus u₂.g P) (k₀+1) rep m)
    (payable : 4*black v ≤ level.K)

variable {U₁ : Finset I} {c₁ : ∀ i, Y i}

omit pre
include nc setup pr seed size₀ size₂ bp bq entry base running reply payable sound
set_option maxHeartbeats 1300000 in
theorem execute :
    let kT := assign ((v,u₁.c),u₁.d,rep)
    let tT := Turn.ticket R G v s₀ kT
    let afterK := remaining M o b (U ∪ Z)
    let toH := activeOwner rank o b u₂.S
    let shade := color γ
    let prev := consume v s₀ u₁.c
    let env₀ := ((v,u₁.c),u₁.d,rep)
    let env := (env₀,s₀,R,G)
    let receipt₀ := Turn.receipt tT
    let bill₀ := Turn.full N ε tT
    let post := Prod.snd (Prod.snd (Prod.fst (receipt₀)))
    let postDesk := chamber v post
    let slots := Hall.change P u₂.V u₂.e
    let newScope := Board.Scope afterK rank o b toH (W \ (U ∪ Z))
    let costP := ∑ z ∈ slots, Decay.arm u₂.e z
    let costQ := ∑ z ∈ slots, Decay.hubs h shade u₂.e z
    let tariff := Cargo.tariff (capacity v) X₀ (costP) (costQ)
    let now := Current M W (U ∪ Z) o b rank γ id v post toH N
    let ticketCost := (P.card + 1 + tariff)
    let charge := Tend.Delivered h toH shade u₂.S u₂.V u₂.e (capacity v)
    let ss := Haul.posed kit (Cargo.panel u₄.c) (chamber v s₀) cache u₁.c u₁.d (p₃+p₀) (q₃+q₀)
    let unit := (env,ss)
    let lim := (1 + 8*Haul.cost kit (p₃+p₀) (q₃+q₀))
    let postProgress := Phase.Progress M W (U ∪ Z) U₁ o b c₁ rank γ id v N R G ε H₀ post (thin+Phase.thin H₀ a b) (sum+(changes a b).card) (bill + bill₀)
    (postProgress) →
    (∀ D : Port.Factors F, Port.width D = Port.width (post).1.2 →
      Gate.Track.Tariff kit level D k₁ ε) →
    ∃ z z'₁ : Place (Axis I Y) F, ∃ new T₁ D₁,
      (Gallery.next setup.bound.slack k₁ J₁).Runs unit
        (post,(z.c,new),z'₁.c,costP,costQ)
        (factor N L₀ * bill₀ + (⌈T₁⌉₊ + (2*N + 1)) + ticketCost) ∧
      now z ∧ Haul.blank z ∧ z.p = u₂.p ∧ z.q = u₂.q ∧
      now z'₁ ∧ newScope z'₁.S ∧ charge z z'₁ (costP) (costQ) ∧
      Cargo.load z.c ≤ Cargo.load u₂.c ∧ Cargo.mass z.c = Cargo.mass u₂.c ∧
      Running kit level (Cargo.panel z.c) (consume v post z.c) new ∧
      D₁ = consume v post z.c ∧ 0 ≤ T₁ ∧
      T₁ + Haul.balance kit level postDesk z.c new ≤ escrow kit level cache m +
        Gate.Track.succeeding kit level prev D₁ (Pipe.plus u₂.g P) lim := by
  intro kT tT afterK toH shade prev env₀ env receipt₀ bill₀ post postDesk slots newScope costP costQ tariff now ticketCost charge ss unit lim postProgress p tag
  obtain ⟨z',paid,z₀,funds⟩ := purchase w d setup pr seed size₀ size₂ bp bq
  have vid := visible p funds
  obtain ⟨⟨mask,new⟩,T₀,t,live,run,t₀⟩ :=
    advance_wp w d pr.cur nc z₀ pr.toPeriod base running reply payable vid (tag _ rfl)
  obtain ⟨z,z'₁,sub,eq,cur,cl,b,g,a,q,y⟩ := commit w d pr.cur nc z₀ vid pr.toPeriod entry
    sound funds live setup.bound.slack
  have spent := run_next (u₅:=z'₁) w setup size₀ size₂ paid t sub
  have cost : 0 ≤ T₀ := le_trans (by positivity) t.1
  have b₁ := (Cargo.debit_keep live).trans (discount w d pr.cur nc z₀ vid pr.toPeriod)
  refine ⟨z,z'₁,new,T₀,_,?_,cur,cl,b,g,a,q,y,?_,?_,?_,rfl,cost,?_⟩
  · rw [eq];exact spent
  · rw [eq];exact b₁
  · rw [eq];rfl
  · rw [eq];exact run
  rw [eq];exact t₀


end NR15.Root.Board.Gallery
