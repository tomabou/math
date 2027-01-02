import NR15.Tier.ZkEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}
variable {u : Supply F} {l : ℤ} {t p : ℕ} {a : Fin n}
  {h : Plan n u} {base : Rescan.Period.Partition n}


theorem Outside.paired (d : Outside c.zone (fun _ => false) pin)
    (a : Upper.Build r c ρ π f (signs s) P A₀) (b : Refill.Labels root ρ c)
    (l : c.FitsLeaves π (signs s)) (e : ∀ i ∈ c.zone, pin i = root i) :
    ∃ base : Rescan.Period.Partition n, base.pin = pin ∧ base.Slender s ∧ Refill.Labels base.pin ρ c := by
  have q : Refill.Labels pin ρ c := by
    refine (upper_part b).2 pin e ?_
    intro i h j g
    by_contra z
    exact d.closed j z ((g.symm.trans (e i h)).symm ▸ b.inside a h)
  have t := upper_template a q l (s:=s) (fun _ _ => rfl)
  have z : Template Set.univ pin s := by
    intro j _ m
    by_cases r : j ∈ c.zone
    · exact t _ r m
    obtain ⟨i,_,p,u,v⟩ := d.pair j r m
    refine ⟨⟨i,p,u⟩,fun _ => ⟨j,i,fun k w => v k ?_ w⟩⟩
    exact fun e => r ((show pin k = j from w) ▸ q.inside a e)
  have x : ∀ i, pin (pin i) = pin i := fun i =>
    if h : i ∈ c.zone then fixed_upper a q h else d.fixed _ h
  exact ⟨⟨pin,x,fun i m => (z i trivial m).1⟩,rfl,fun i m => (z i trivial m).2,q⟩

structure Seeded (n : ℕ) (u : Supply F) (c : Upper (Fin n)) (root ρ : Fin n → Fin n)
    (π f : Fin n → ℤ) (s : Fin n → Bool) (P : FamilyOut F (Fin n))
    (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)) : Prop where
  width : u.1.1 = n
  length : u.1.2.1 = c.nodes
  upper : ∃ r, Upper.Routed (orderTag n u.1.2) (recall root u.1.2 s u.2.2.2.2)
    r 0 c ρ π f (signs s) P A₀
  bits : color u = s
  prices : payline u 0 = π
  pin : ∀ i, mark u 0 i = (root i).val
  outside : Outside c.zone (fun _ => false) root
  labels : Refill.Labels root ρ c
  fits : c.FitsLeaves π (signs s)

theorem Seeded.prepared [NeZero n] (d : Seeded n u c root ρ π f s P A₀) :
    ReadyLog n u root := by
  have y := d.bits
  subst s
  obtain ⟨r,k⟩ := d.upper
  obtain ⟨base,e,sl,g⟩ := d.outside.paired k.kept.taped.built d.labels d.fits
    (fun _ _ => rfl)
  subst root
  have sp : (orderTag n u.1.2).Span 0 u.1.2.1 c.zone := by
    simpa only [d.length,Nat.zero_add] using k.kept.taped.span
  have z := plan d.width (fun i => lt_of_eq_of_lt (d.pin i) (base.pin i).isLt) sp
  have w : Layout u 0 base := ⟨d.pin,sl⟩
  refine ⟨z,?_,⟨base,rfl,w⟩,⟨c.zone,sp⟩⟩
  intro t y
  exact Flow.upper_prefix (h:=z) w k g d.fits w Away.refl
    (fun i _ => ⟨congrFun d.prices i,rfl⟩) (fun i => by unfold signs;split <;> decide)
    (Nat.zero_le t) (by rwa [Nat.zero_add,← d.length])


end NR53.Recovery.Mid.Fir

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



variable {start : V → ℕ} {C : Matrix (Fin n) (Fin n) F}


variable {J : Set (Fin n)}
open Replace.Adaptive


open NR53.Recovery.Mid.Fir NR53.Recovery.Mid.Fir.Fast NR53.Branched.UpperFile
variable {source : Supply F} {cold : Fin n → Bool}

set_option maxHeartbeats 1800000 in
theorem Locked.seeded
    (a : Locked κ θ π (signs cold) Γ slot time cards o c d univ τ Q A₀)
    (q : Silent (orderTag n source.1.2) θ π (signs cold) Γ start time cards 0 a₁ univ Q' A₁)
    (h : Freeze Γ time cards π π₁ ρ)
    (f : FitsInside d.full A₀ (Spin.physical K))
    (e : Seeded n source a₁ φ θ π π₁ cold Q' A₁)
    (m : Blank a₁.full H)
    (gaze : ∀ k < source.1.2.1, ∀ L A, (∀ i, (orderTag n source.1.2).zone k i ↔ i ∈ L) →
      (orderTag n source.1.2).Readout ((orderTag n source.1.2).motion (forestForm H A₁)) k L A →
        recall φ source.1.2 cold source.2.2.2.2 k L A) (g : V) :
    Anchored n (LoggedEcho a.ledger θ π Γ (fun g => (cards g).operator) (fun g => (cards g).core)
      (orderTag n source.1.2) start K g) source φ (Γ g) (cards g).axis (signs cold)
      (cards g).price (cards g).core (cards g).operator := by
  have y := e.bits
  subst cold
  have odd (i : Fin n) : signs (color source) i % 2 = 1 := by unfold signs;split <;> decide
  have b := q.fits h odd (fun g w => a.fits odd f w)
  obtain ⟨_,G,J,g₀,y,w,v⟩ := q.focus h odd b
    (fun x => ⟨x,fun _ => rfl⟩) (confined_id _ ∅) (Set.empty_disjoint _) (orderTag n source.1.2).first (mem_univ g)
  have t := a.fits odd f (mem_univ g)
  obtain ⟨⟨P,U,Z,u,s,m₀,pos,pin,al,leg,off,cross,sm,half,all,k,z₀,eq,j⟩,before,later⟩ :=
    q.direct h odd ((orderTag n source.1.2).follows_motion (forestForm H A₁))
      (by intro i h; exact (Nat.not_lt_zero _ h).elim) m (fun _ _ _ => rfl)
      (fun k r d => by change k < source.1.2.1 at d; rw [e.length] at d; omega) (mem_univ g)
  have loc := q.localLabels e.labels e.fits (mem_univ g)
  refine ⟨odd,start g,time g,true,θ,π,P,U,Z,u,s,m₀.map gaze,pos,pin,al,leg,off,cross,sm,
    fun _ => half,all,k,gaze _ k.valid _ _ k.area z₀,eq,j,loc.1,loc.2,
      fun i _ => ⟨congrFun e.prices i,rfl⟩,before,later,?_⟩
  intro Δ echo
  rw [j] at t
  have inside := Upper.Build.down t echo.clean.build cross
  have job := echo.observeEcho (π':=π) (s':=signs (color source)) (fun _ _ => ⟨rfl,rfl⟩) inside g₀ y w v
  refine ⟨true,P,U,Z,u,s,job.1.taped,leg,al,isolated pin off sm,j,eq,?_⟩
  change Realizes _ _ (cards g).core _
  rw [eq]
  exact all 1 (by norm_num)

end NR53.Wedge.Spin.Deferred.Nested

