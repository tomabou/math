import NR15.Root.GalleryBelt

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
include setup pr seed
theorem step :
    let kT := assign ((v,u₁.c),u₁.d,rep)
    let tT := Turn.ticket R G v s₀ kT
    let receipt₀ := Turn.receipt tT
    let bill₀ := Turn.full N ε tT
    let post := Prod.snd (Prod.snd (Prod.fst (receipt₀)))
    let postPermit := Admissible rank o b (W \ (U ∪ Z)) id γ v (post).1.1 (post).1.2
    s₀.1.1.1 < G →
    postPermit ∧
    ∃ U₁ c₁, Phase.Progress M W (U ∪ Z) U₁ o b c₁ rank γ id v N R G ε H₀
      post (thin+Phase.thin H₀ a b) (sum+(changes a b).card) (bill + bill₀) := by
  intro kT tT receipt₀ bill₀ post postPermit y
  exact ⟨Turn.permitted w.hit.claim d pr (issued w pr.cur.toRecord) seed,
    Turn.onward w.hit.claim d pr (issued w pr.cur.toRecord) setup y⟩

omit pr seed d w in
theorem opened :
    let kT := assign ((v,u₁.c),u₁.d,rep)
    let tT := Turn.ticket R G v s₀ kT
    let toS := activeSet rank o b u₂.S
    let toH := activeOwner rank o b u₂.S
    let receipt₀ := Turn.receipt tT
    let bill₀ := Turn.full N ε tT
    let post := Prod.snd (Prod.snd (Prod.fst (receipt₀)))
    let postOpened := Prepared M W (U ∪ Z) o b rank γ id v post toH toS N R ε X₀
    let postProgress := Phase.Progress M W (U ∪ Z) U₁ o b c₁ rank γ id v N R G ε H₀ post (thin+Phase.thin H₀ a b) (sum+(changes a b).card) (bill + bill₀)
    let postPermit := Admissible rank o b (W \ (U ∪ Z)) id γ v (post).1.1 (post).1.2
    postProgress →
    postPermit →
    Cargo.Work ε X₀ R (width (post).1.2) →
    postOpened := by
  intro kT tT toS toH receipt₀ bill₀ post postOpened postProgress postPermit p g t
  exact prepared p.cur (active_realm ..) g setup.room
    (((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_succ _)).trans setup.lim.rows) t

omit setup pr seed d w in
theorem visible :
    let kT := assign ((v,u₁.c),u₁.d,rep)
    let tT := Turn.ticket R G v s₀ kT
    let afterK := remaining M o b (U ∪ Z)
    let toS := activeSet rank o b u₂.S
    let toW := (toS ∪ namesOf Y ((W \ U) \ Z))
    let ι := slot v id
    let shade := color γ
    let receipt₀ := Turn.receipt tT
    let bill₀ := Turn.full N ε tT
    let post := Prod.snd (Prod.snd (Prod.fst (receipt₀)))
    let budget := ∃ p ≤ u₂.p, ∃ q ≤ u₂.q, Filed rank o b (W \ (U ∪ Z)) id γ v z' (post).1.2 N (Cargo.mass u₂.c) p q
    let Dpost := Carrier.overlay (capacity v) (Cargo.mass u₂.c) (post).1.2 z'
    let postProgress := Phase.Progress M W (U ∪ Z) U₁ o b c₁ rank γ id v N R G ε H₀ post (thin+Phase.thin H₀ a b) (sum+(changes a b).card) (bill + bill₀)
    postProgress →
    budget →
    Display.Printed afterK toW ι shade (capacity v) (Cargo.mass u₂.c) z' Dpost := by
  intro kT tT afterK toS toW ι shade receipt₀ bill₀ post budget Dpost postProgress p z
  obtain ⟨_,_,_,_,q⟩ := z
  exact p.cur.toRecord.printed q p.cur.display sub _


end NR15.Root.Board.Gallery
