import NR53.LapwingCycleRunState

/-! Folding zero edges of the tree preserves every live unit rate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}
open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}
open Spin.Deferred.Ledger UpperFile
variable {d h : ℕ} {S₀ : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S₀) n}
  {costs : Fin m → ℤ} {J₀ : Selection m} {L₀ : Prices d h}
open Packing Recovery Phys.Bands.Level Tables
variable {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {B₀ : Base V₀ n} {depth : V₀ → ℕ} {H₀ r₀ D₀ : ℕ} {x₀ : Cabinet F}
  {stack : IndexStack F} {R₀ : Region} {ν : V₀ → R₀.H}
  {P₀ : V₀ → Tagged F (Fin n) (Fin m)} {C₀ : Matrix (Fin n) (Fin n) F}
  {τ₀ : Fin n → Fin m → Prop} {s₀ : Fin n → ℤ} {g₀ : V₀}
open Repair.Actual Repair.Actual.Observed Phys.Reader.Collect.Splitter
variable {K₀ : Mat F d m} {b : Addr} {u₀ : Mem ℕ} {shape : Fin n → Spin.Structure (Fin n)}
  {span₀ : Fin n → ℕ} {y₀ : Cabinet F}
open Ordinary Recovery.Extract Substitute.Pool Rack
variable [Fintype U] {D₁ : Family F (Fin n) U} {R₁ : Hubs D₁ G} {T₁ : Set G}
  {δ : ℝ} {p₁ : Recovery.Book.Solver F}
  {H N r t₀ : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₁ : G → Tagged F (Fin n) (Fin (m+n))}
  {board : Tableau F} {l : Answer} {opt : ℕ × ℕ × Bool}
  {g₁ : Fin n → Prop} {q₁ : Fin n → Fin n} {ι : ↥(chosen d l.2) → Fin n}
  {z₀ : Depot F} {τ₁ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n}
open NR53.Interval
variable {k₀ : ℕ} {e₀ : ↥(chosen d l.2) → Fin n} {v : Recovery.Extract.Readout F}
  {task : NR53.Interval.Request F} {machine : Stock.Engine F k₀ δ} {panel : Tableau F}
variable {rank span tick : ℕ} {ρ₀ : Fin n → ℕ} {prior₀ : Cabinet F}
  {ans : Answer} {lab : Mem ℕ}
open NR53.Branched.Rescan.Period.Bound
variable {n₀ κ₀ : ℕ} {book : Ledger.Log F}
    {o : Ledger.Atlas F V₀ n₀ d m}
    {ι₀ : Fin n ↪ Fin n₀} {U₁ : V₀ → Act F n₀}
    {J₁ : Selection m} {Δ : Set (Fin n)} {head : Mem ℕ}
variable {img : Matrix (Fin n) (Fin n) F}
open scoped symmDiff
open Restitch 
variable {a₀ : Kit F} {marks ids : Mem Bool} {N₀ K₁ : ℕ}
  {Z E₀ V₁ J₂ : Selection m} {σ₁ : Stock.Ticket}
variable {kit₀ : Kit F} {z₁ : Turn F} {w₁ : ℕ}
variable {path : ℕ → Prices d h}

section
variable {L' : Prices d h} {Z₀ : Selection d} {f₀ : Mem ℕ}
open Stock
variable {go : Bool} {cut : ℕ}

theorem Operating.same_prices
    (b : Operating o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ δ k₀ K₁ N₀ N rank H)
    (feas : Feasible K₀ costs L' J₀ (chosen d l.2))
    (eq : ∀ i ∈ chosen d l.2, L'.price i = L₀.price i) :
    Operating o K₀ costs L' J₀ κ₀ l Z E₀ opt z₁ δ k₀ K₁ N₀ N rank H := by
  obtain ⟨n,p,τ,root,ρ,prior,g,q,e,U,G,fu,fg,D,R,mo,act,info,gates⟩ := b.record
  obtain ⟨j,D₀,J,C,v,sel,s,r,a,b₀,t,rate,k,y,z⟩ := mo.active
  have u : chosen d z₁.params.2.2.1.2 = chosen d l.2 := by rw [b.params]
  refine ⟨b.settings,b.params,b.marked,b.screen,b.bounds,b.reserve,b.cap,b.primed,
    n,p,τ,root,ρ,prior,g,q,e,U,G,fu,fg,D,R,?_,act,info,gates⟩
  refine ⟨by rw [u]; exact feas,mo.visible,mo.paint,j,D₀,J,C,v,sel,s,r,a,b₀,t,
    ⟨rate.pair,?_⟩,k,y,z⟩
  intro i
  rw [rate.solo,eq i.val (u ▸ i.property)]

end

/-! Only proper singleton deletions spend the carried journal reserve. -/
theorem FrameBounds.next (q : FrameBounds o δ k₀ H t₀ N N₀ K₁ κ₀ opt)
    (limit : κ₀ + 1 ≤ 64*opt.1^12) : FrameBounds o δ k₀ H t₀ N N₀ K₁ (κ₀+1) opt :=
  ⟨q.positive,q.cap,q.depth,q.rows,q.ambient,limit,q.pins,q.space,q.two,q.depth',
    q.threshold,q.fee,q.large,q.kp,q.de,q.ordinary⟩

theorem CertifiedCall.live_eq
    (u : CertifiedCall o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ machine K₁ N₀ N rank H J₂) :
    (z₁.reversal machine).live = (chosen d (z₁.reversal machine).answer.2).card := by
  unfold Reversal.live
  rw [u.rows]

theorem CertifiedCall.drop_iff
    (u : CertifiedCall o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ machine K₁ N₀ N rank H J₂) :
    z₁.drop machine = true ↔ (chosen d (z₁.reversal machine).answer.2).card <
      (chosen d l.2).card :=
  u.step.flags.move

theorem Operating.spend
    (b : Operating o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ δ k₀ K₁ N₀ N rank H)
    (u : CertifiedCall o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ machine K₁ N₀ N rank H J₂)
    (go : z₁.drop machine = true) :
    let t := (chosen d (z₁.reversal machine).answer.2).card
    FrameBounds o δ k₀ H z₁.params.1 N N₀ K₁ (κ₀+1) opt ∧
      κ₀+1+t ≤ 64*opt.1^12 ∧ t ≤ opt.2.1 := by
  intro t
  have := u.drop_iff.mp go
  have := b.reserve
  have := b.cap
  exact ⟨b.bounds.next (by omega),by omega,by omega⟩

/-! At a positive nonterminal exchange rearm using exactly the issued kit and replacement ledger. The comparison set remains fixed. -/
set_option maxHeartbeats 1900000 in
theorem Operating.rearm
    (b : Operating o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ δ k₀ K₁ N₀ N rank H)
    (u : CertifiedCall o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ machine K₁ N₀ N rank H J₂)
    (go : z₁.drop machine = true)
    (hi : 0 < (z₁.reversal machine).live) :
    Operating o K₀ costs L₀ J₂ (κ₀+1) (z₁.reversal machine).answer Z E₀ opt
      (z₁.rearmed machine) δ k₀ K₁ N₀ N rank H := by
  obtain ⟨a,marks,ids,t,book,rfl⟩ :
      ∃ a : Kit F, ∃ marks ids t book, z₁ = a.call d m l opt marks ids t book :=
    ⟨_,_,_,_,_,b.eta⟩
  let z := a.call d m l opt marks ids t book
  let j := z.reversal machine
  have live : (chosen d j.answer.2).Nonempty := card_pos.mp (u.live_eq ▸ hi)
  obtain ⟨σ,μ,U,G,fu,fg,D,R,mo,info,act,gates⟩ := u.stored.watch live
  obtain ⟨q,room,cap⟩ := b.spend u go
  have lib := Turn.rearmed_primed u.valid hi u.space
  have span : j.next.span = opt.1^2 := congrArg (fun s : ℕ => s^2) u.scale
  rw [span] at act
  obtain ⟨i,v⟩ := live
  have : NeZero j.next.width := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _)
    (Restart.Units σ ⟨i,v⟩).isLt)⟩
  exact Operating.mk_call (a₀:=j.next.logical) (book:=j.book.run) (l:=j.answer)
    (opt:=opt) (t₀:=t) (marks:=marks) (ids:=ids) mo act info gates q room cap
    lib.library b.marked b.screen

/-! A repeated search uses the same or the rearmed cabinet. Reserve one more ledger line for the final return. -/
section
variable {L' : Prices d h} {Z₀ : Selection d} {f₀ : Mem ℕ}
open Stock
variable {go : Bool} {cut : ℕ}

theorem Operating.resume
    (b : Operating o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ δ k₀ K₁ N₀ N rank H)
    (s : κ₀ + (chosen d l.2).card + 1 ≤ 64*opt.1^12)
    (u : CertifiedCall o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ machine K₁ N₀ N rank H J₂)
    (pos : 0 < (z₁.reversal machine).live)
    (feas : Feasible K₀ costs L' J₂ (chosen d (z₁.reversal machine).answer.2))
    (eq : ∀ i ∈ chosen d (z₁.reversal machine).answer.2, L'.price i = L₀.price i) :
    ∃ (l' : Answer) (κ : ℕ),
      chosen d l'.2 = chosen d (z₁.reversal machine).answer.2 ∧
      κ + (chosen d l'.2).card + 1 ≤ 64*opt.1^12 ∧
      Operating o K₀ costs L' J₂ κ l' Z E₀ opt
        (if z₁.drop machine then z₁.rearmed machine else z₁) δ k₀ K₁ N₀ N rank H := by
  by_cases t : z₁.drop machine = true
  · rw [ite_eq_left t]
    refine ⟨_,κ₀+1,rfl,?_,(b.rearm u t pos).same_prices feas eq⟩
    have z := u.drop_iff.mp t
    omega
  rw [ite_eq_right t]
  have a := mt u.drop_iff.mpr t
  have e := Finset.eq_of_subset_of_card_le u.step.out.sub (le_of_not_gt a)
  have j := u.step.idle a
  rw [j,e] at feas
  rw [e] at eq
  rw [j]
  exact ⟨l,κ₀,e.symm,s,b.same_prices feas eq⟩

end

end NR53.Branched.Rescan.Period
