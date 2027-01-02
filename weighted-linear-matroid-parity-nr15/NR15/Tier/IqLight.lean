import NR15.Tier.IpLight
import NR15.Tier.JaLight
import NR15.Tier.DfStorm
import NR15.Blank.Stable
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}


namespace Express
universe ug
variable {ex : NR15.Exception.Solver.{ug} F} {Q₁ Q₂ : ℕ}

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {ι₀ : ℕ → ℕ}

open NR15.Laurel
variable {χ₁ : Fin n → Bool}

open NR15.Flag.RT
variable {r : Bool} {chk chk₁ : Check F (Fin n)}
  {rel : Fin n → Fin n → Prop} {Δ : Set (Fin n)}



variable {L₁ : ℕ}

variable {ε : ℝ}

set_option maxHeartbeats 2400000 in
theorem light_metered (ex : NR15.Exception.Solver.{ug} F)
    (u : Received task s c τ d N H b₁ t₀ T z₀.old z W₀ K (topForm O A₀))
    (r : Arrival z T (initial n z K) τ.root (topForm O A₀) x₁ V C M)
    (s₁ : JoinedAt n d b W solver (command n d b x₁.cabinet buf) c τ
      (localPeer ((Branched.layout task).restrict s) c)
      x₁.cabinet (active n x₁.cabinet buf) X C M G D a₁ α β P E E₁ B p q O₁ M')
    (fall : Fallen n z T x₁.cabinet δ)
    (l : MiddleLayer n d N H b W c τ (localPeer ((Branched.layout task).restrict s) c)
      x₁.cabinet X C M buf)
    (safe : X ⊆ outside c) (iss : Uncut.Issuer F) (hs : HotSolves solver) (ev : Even n)
    (ok : Runnable n d N H b W k Q₁ Q₂ solver (command n d b x₁.cabinet buf))
    (k₀ : Founded n d N H R b₁ t₀ T (engine ex solver n d H (6*T) b x₁ buf V).1) :
    let a₁ := engine ex solver n d H (6*T) b x₁ buf V
    let y := (retrace T x₁.saved (6*T) a₁).1
    Elapsed c z₀.old τ.base (rowBits n d) (Pinnacle.skip N H b (rowBits n d) c) (2*T) y ∧
    Stable N H z₀.old (logbook y) (rowBits n d) (2*T) := by
  let w := command n d b x₁.cabinet buf
  let m := active n x₁.cabinet buf
  let z' := replanted solver w n (6*T) x₁ m (tickets n m buf)
  have r₀ : Rect z' (refresh ex solver w n d H V) (transport D C) :=
    JoinedAt.rect s₁ ex ok.former ok.later iss hs r.data
      (R:=6*T) (labels:=tickets n m buf) (U:=shiftedTrials solver w n (6*T) x₁.trials) rfl
  have r₁ : Rows (Pencil.vectors n x₁) (6*T) D z' :=
    rows_shifted (s₁.probe (tape_size n d b x₁.cabinet buf) iss hs)
  have t := s₁.restoration l.names r₀ (show z' = replant solver w n x₁.cabinet m
    (tickets n m buf) (6*T) (shiftedTrials solver w n (6*T) x₁.trials) from rfl)
  have st := s₁.state l.names (show z' = replant solver w n x₁.cabinet m
    (tickets n m buf) (6*T) (shiftedTrials solver w n (6*T) x₁.trials) from rfl)
    (r.state u.first.typed u.first.state) iss hs ev
  obtain ⟨D₀,Y,v⟩ := r.resume_all u.first t r₁ st
  obtain ⟨pin,Y₀,s⟩ := s₁.posting.panels_fast s₁.extracted s₁.intro s₁.service l.names
  have h₀ : Patched n X x₁.cabinet (ledger n w.file.rows (tickets n m buf) (jobOut solver w)) q pin z' :=
    s.patched s₁.marked s₁.posting.typed (6*T) (shiftedTrials solver w n (6*T) x₁.trials)
  refine ⟨metered ex u r s₁ fall l safe iss hs ev ok k₀,?_⟩
  have levels := (rootbook v.full.table).valid
  obtain ⟨_,_,_,_,a₀,_,_⟩ := v.full.parts
  have ch := charted_raw a₀ v.full.source levels
  have step := passage r v
  intro x i
  have bal := Lobby.balanced N H x (rowBits n d)
  have a := l.order
  unfold Authorized at a
  dsimp only at a
  have mono := lit_amount s₁.service s₁.intro.supply s₁.canonical iss hs s₁.warm k₀.chart h₀ s
    s₁.posting.region rfl u.origin.chart fall l.clip
    (order_light a s₁.intro s₁.extracted fall u.origin.chart l.clip u.origin.paid r.start)
    (mask:=Lobby.charged N H x (rowBits n d) ∅) (by rw [s₁.width];exact bal) i
  rw [s₁.width] at mono
  exact (Express.Span.switched k₀.chart ch step k₀.valid _ i).trans
    (Nat.add_le_add mono (by omega))

def LightReturn (task : Reprice.Task (Ordinary.Name p₁ S₀) n) (s : S ⊆ S₀)
    (d N H b t T lo : ℕ) (z₀ : Shelf F) (c : Upper (Fin n)) (f : Fin n → Fin n)
    (π : Fin n → ℤ) (J : Matrix (Fin n) (Fin n) F) (y₀ : Refit.Return F) : Prop :=
  ∃ G, BasisMove ((Branched.layout task).restrict s) G ∧ Block (outside c) G ∧
  ∃ y U, y₀ = (Pivot.wheel (Rail.next n d (backdrop n d z₀ (canvas (transport G J))) y)
        U (Release.report n d y).2.1 (Release.report n d y).2.2, (Observed.stack n y).2.1) ∧
    (PayIn c (completed f task) π (leafPrice n y) ∧ (∀ i ∉ c.zone, leafPrice n y i = π i)) ∧
    (Elapsed c z₀.old π (rowBits n d) (Pinnacle.skip N H lo (rowBits n d) c) (2*T) y ∧
     Stable N H z₀.old (logbook y) (rowBits n d) (2*T)) ∧
    ∃ ξ P E A ζ P₁ E₁ q P₂ E₂ O₁, topForm A E = transport G J ∧
      Rail.Recovered task s d N H b t (backdrop n d z₀ (canvas (transport G J))) c f π E A y U
        ξ P E A ζ P₁ E₁ q P₂ E₂ O₁

set_option maxHeartbeats 2800000 in
theorem light_enact (ex : NR15.Exception.Solver.{ug} F)
    (e : Rail.Grant task s d N H R b₁ t₀ T z₀ V₀ W₀ D' p₀ u₁ h₁ a c f root π q₁ Q A₀ O)
    (u : Received task s c τ d N H b₁ t₀ T z₀.old z W₀ K (topForm O A₀))
    (r : Arrival z T (initial n z K) τ.root (topForm O A₀) (tipped T z W₀).1 (tipped T z W₀).2 C M)
    (w : τ.root = completed f task) (j : leafPrice n z = π)
    (x : Permitted n d N H b c τ (localPeer ((Branched.layout task).restrict s) c) ((tipped T z W₀).1.cabinet) π (topForm O A₀) buf)
    (hear : Arc.Aural z₀.old π (topForm O A₀) (neighbours (localPeer ((Branched.layout task).restrict s) c)) Δ ((tipped T z W₀).1.cabinet)
      (chosen (currentPin n ((tipped T z W₀).1.cabinet)) π τ.base))
    (cost : Tidy.Invoice n z₀.old (fun i => π i ≠ τ.base i) L₁)
    (t : b*L₁ ≤ H*Q₁) (z₂ : b*k ≤ H*Q₂)
    (more : ∀ i, π i ≠ τ.base i → i ∈ Δ)
    (h : Δ.toFinset.card ≤ k)
    (b₂ : b < b₁) (bp : 0 < b) (bh : b ≤ H)
    (w₀ : N*b ≤ W*(H*H)) (w₁ : b*W ≤ 2*N)
    (iss : Uncut.Issuer F) (hs : HotSolves solver) (ev : Even n)
    (paid : Rates ε n d N H R T b k Q₁ Q₂ W) :
    Passport ex ε n d p₁ N H R b₁ t₀ T b W k Q₁ Q₂ solver z W₀ buf
      (tax ε N H R b k Q₁ Q₂) (logFactor (36*N)) ∧
    ∃ G, BasisMove ((Branched.layout task).restrict s) G ∧ Block (outside c) G ∧
    let v := intermediate ex solver n d H T b z W₀ buf
    (PayIn c (completed f task) τ.base (leafPrice n (top T z W₀ v).1) ∧
      (∀ i ∉ c.zone, leafPrice n (top T z W₀ v).1 i = τ.base i)) ∧
    (Elapsed c z₀.old τ.base (rowBits n d) (Pinnacle.skip N H b (rowBits n d) c) (2*T)
      (top T z W₀ v).1 ∧
     Stable N H z₀.old (logbook (top T z W₀ v).1) (rowBits n d) (2*T)) ∧
    Closed task s d N H R b₁ t₀ T z₀ c f τ.base (transport G (topForm O A₀))
      v.1 (top T z W₀ v).1 v.2 := by
  obtain ⟨δ,fall,l⟩ := granted e u r j w₀ x
  have eq := r.start.trans j
  obtain ⟨p₂,a₁,α,β,P,E,E₁,B,p,q,O₁,G,D,M',s₁⟩ :=
    l.join (by rw [eq]) fall u.origin r.start iss hs
  have tape := e.ok.tape
  rw [← eq] at tape
  obtain ⟨ι₀,cp⟩ := compared u.origin.chart fall l.clip s₁.extracted tape e.ok.length e.stored.strong.ripe
  let Y := chosen (currentPin n ((tipped T z W₀).1.cabinet)) π τ.base
  have seen : Arc.Aural z₀.old (leafPrice n ((tipped T z W₀).1.cabinet)) (Uncut.change C M) (neighbours (localPeer ((Branched.layout task).restrict s) c))
      Δ ((tipped T z W₀).1.cabinet) Y := by
    rw [eq,r.physical]
    exact hear
  rw [← eq] at cost more
  have run := run_arc s₁ l cp seen more (fun _ _ => ⟨Or.inl rfl,Or.inr rfl⟩)
    cost t z₂ h e.scale bp bh w₀ w₁ iss hs
  obtain ⟨b₀,safe⟩ := s₁.outer e.space x.active.safe
  obtain ⟨p₀,r₀⟩ := passport ex e u r s₁ w fall l b₂ iss hs ev run bh w₀ paid
  exact ⟨p₀,G,b₀,safe,r₀.1,light_metered ex u r s₁ fall l x.active.safe iss hs ev run p₀.founded,r₀.2⟩
set_option maxHeartbeats 2000000 in
theorem light_price (ex : NR15.Exception.Solver.{ug} F)
    (e : Rail.Grant task s d N H R b₁ t₀ T z₀ V₀ W₀ D' p₀ u₁ h₁ a c f root π q₁ Q A₀ O)
    (u : Received task s c τ d N H b₁ t₀ T z₀.old z W₀ K (topForm O A₀))
    (w : τ.root = completed f task) (j : leafPrice n z = π)
    (x : Permitted n d N H b c τ (localPeer ((Branched.layout task).restrict s) c)
      (tipped T z W₀).1.cabinet π (topForm O A₀) buf)
    (hear : Arc.Aural z₀.old π (topForm O A₀) (neighbours (localPeer ((Branched.layout task).restrict s) c))
      Δ ((tipped T z W₀).1.cabinet) (chosen (currentPin n (tipped T z W₀).1.cabinet) π τ.base))
    (cost : Tidy.Invoice n z₀.old (fun i => π i ≠ τ.base i) L₁)
    (t : b*L₁ ≤ H*Q₁) (z₂ : b*k ≤ H*Q₂)
    (more : ∀ i, π i ≠ τ.base i → i ∈ Δ)
    (h : Δ.toFinset.card ≤ k)
    (b₂ : b < b₁) (bp : 0 < b) (bh : b ≤ H)
    (w₀ : N*b ≤ W*(H*H)) (w₁ : b*W ≤ 2*N)
    (iss : Uncut.Issuer F) (hs : HotSolves solver) (ev : Even n)
    (paid : Rates ε n d N H R T b k Q₁ Q₂ W)
    (eq : z = arrived d z₀ V₀ D' p₀ u₁ h₁ a) :
    PriceBook ex solver ε n d p₁ N H R b₁ t₀ T b k Q₁ Q₂ W z₀ V₀ W₀ D' p₀ u₁ h₁ a buf ∧
    LightReturn task s d N H b₁ (t₀+(5*T+4)) T b z₀ c f τ.base (topForm O A₀)
      (result ex solver n d H R T b z₀ V₀ W₀ D' p₀ u₁ h₁ a buf) := by
  subst z
  obtain ⟨C,M,r⟩ := u.move.dock
  obtain ⟨p,G,g,r₀,t₀,y⟩ := light_enact ex e u r w j x hear cost t z₂ more h b₂ bp bh w₀ w₁ iss hs ev paid
  exact ⟨⟨issued e paid.setup paid.width paid.delay,p⟩,G,g,r₀,_,_,rfl,t₀,y⟩

local notation "sub₀" => after d T z₀ V₀ W₀ D' p₀ u₁ h₁ a
local notation "tokens" => reserve n d z₀ inc mates U

set_option maxHeartbeats 3000000 in
theorem light_restore (ex : NR15.Exception.Solver.{ug} F)
    (e : Rail.Grant task s d N H R b₁ t₀ T z₀ V₀ W₀ D' p₀ u₁ h₁ a c f root π q₁ Q A₀ O)
    (margin : Lobby.Margin c z₀.old (2*T)) (sorted : Canopy.Sorted n z₀.old)
    (sml : SmallTable n d N H z₀.old (topForm O A₀) U)
    (l : Light d N H b c (sub₀) π p)
    (hear : Arc.Aural z₀.old π (topForm O A₀) (neighbours (localPeer ((Branched.layout task).restrict s) c))
      Δ (sub₀) (chosen (currentPin n (sub₀)) π p))
    (cost : Tidy.Invoice n z₀.old (fun i => π i ≠ p i) L₁)
    (rise : ∀ i, π i ≤ p i ∧ p i ≤ π i + 8)
    (parity : ∀ i, p i % 2 = π i % 2)
    (next : ∀ i : Fin n, inc i.val = p i)
    (mate : ∀ i ∈ outside c, mates i.val = (((Branched.layout task).restrict s).peer i).val)
    (t : b*L₁ ≤ H*Q₁) (z₂ : b*k ≤ H*Q₂)
    (more : ∀ i, π i ≠ p i → i ∈ Δ)
    (h : Δ.toFinset.card ≤ k)
    (b₂ : b < b₁) (bp : 0 < b) (bh : b ≤ H)
    (iss : Uncut.Issuer F) (hs : HotSolves solver) (ev : Even n) (dt : 0 < ε) :
    PriceBook ex solver ε n d p₁ N H R b₁ t₀ T b k Q₁ Q₂ (allot N H b)
      z₀ V₀ W₀ D' p₀ u₁ h₁ a (tokens) ∧
    LightReturn task s d N H b₁ (t₀+(5*T+4)) T b z₀ c f p (topForm O A₀)
      (result ex solver n d H R T b z₀ V₀ W₀ D' p₀ u₁ h₁ a (tokens)) := by
  let τ : Account n := ⟨completed f task,e.base.sleep.stable,p⟩
  obtain ⟨_,_,v⟩ := e.entered
  have u := received e v (τ:=τ) rfl parity margin sorted
  have x := enabled e u rfl sml l bh rise next mate
  obtain ⟨w₀,w₁,w₂⟩ := allocated e.scale bp bh
  exact light_price ex e u rfl v.leaf x hear cost t z₂ more h b₂ bp bh w₀ w₁ iss hs ev
    (rates e.scale bp bh w₂ dt) rfl

end Express
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
end



